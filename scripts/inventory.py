"""Index verified upstream Lean files and find byte-identical copies across projects."""
import argparse
import csv
import gzip
import hashlib
import re
from pathlib import Path
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "data/source-files.tsv.gz"
FIELDS = ["project", "module", "archive", "lines", "sha256", "imports"]
IMPORT = re.compile(rb"^([ \t]*(?:(?:public|private|meta) +)*import +(?:all +)?)([a-zA-Z0-9_.]+)", re.M)


def strip_comments(text):
    """Blank out line comments and (nested) block comments, docstrings included, keeping the
    line breaks."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif depth and two == "-/":
            depth, i = depth - 1, i + 2
        elif not depth and two == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i] if text[i] == "\n" or not depth else " ")
            i += 1
    return "".join(out)


def project_imports(source):
    return " ".join(name.decode() for _, name in IMPORT.findall(source)
                    if name != b"Mathlib" and not name.startswith(b"Mathlib."))


def rebuild(directory):
    rows = {}
    for line in (ROOT / "data/tarballs.sha256").read_text().splitlines():
        expected, name = line.split()
        archive = directory / name
        with archive.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
                raise SystemExit(f"Checksum mismatch for {name}")
        with tarfile.open(archive, "r|gz") as tar:
            for member in tar:
                if not member.isfile() or not member.name.endswith(".lean"):
                    continue
                top, project, src, path = member.name.split("/", 3)
                if (top, src) != ("Arithmetic", "src"):
                    raise SystemExit(f"Unexpected path {member.name}")
                key = project, path.removesuffix(".lean").replace("/", ".")
                if key in rows:
                    raise SystemExit(f"Duplicate module {key}")
                source = tar.extractfile(member).read()
                rows[key] = (name, source.count(b"\n"), hashlib.sha256(source).hexdigest(),
                             project_imports(source))
    # Sort by digest to keep matching copies adjacent in the compressed index.
    with gzip.GzipFile(INDEX, "wb", mtime=0) as out:
        out.write(("\t".join(FIELDS) + "\n").encode())
        for key in sorted(rows, key=lambda k: (rows[k][2], k)):
            out.write(("\t".join(map(str, (*key, *rows[key]))) + "\n").encode())


def source_path(row):
    path = row["module"].replace(".", "/")
    return f"Arithmetic/{row['project']}/src/{path}.lean"


def indexed_rows():
    with gzip.open(INDEX, "rt") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def verified_sources(directory, rows):
    """Stream each relevant archive once. Check each requested file before yielding it."""
    pending = {}
    for row in rows:
        pending.setdefault(row["archive"], {})[source_path(row)] = row
    for name, paths in pending.items():
        archive = directory / name
        if not archive.is_file():
            raise SystemExit(f"Download {name} to {directory} to read {next(iter(paths))}")
        with tarfile.open(archive, "r|gz") as tar:
            for member in tar:
                if member.name not in paths or not member.isfile():
                    continue
                row = paths.pop(member.name)
                source = tar.extractfile(member).read()
                if hashlib.sha256(source).hexdigest() != row["sha256"]:
                    raise SystemExit(f"Checksum mismatch for {member.name}")
                yield row, source
                if not paths:
                    break
        if paths:
            raise SystemExit(f"Missing {next(iter(paths))} in {archive}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", type=Path, metavar="ARCHIVE_DIR")
    query = parser.add_mutually_exclusive_group()
    query.add_argument("--read", nargs=3, metavar=("ARCHIVE_DIR", "PROJECT", "MODULE"),
                       help="write the original Lean file to stdout after checking its SHA-256")
    query.add_argument("--name", metavar="CODE", help="show local evidence for a coded name")
    query.add_argument("--copies", nargs=2, metavar=("PROJECT", "MODULE"))
    args = parser.parse_args()
    if args.rebuild:
        rebuild(args.rebuild)
    if args.name:
        with (ROOT / "data/name-evidence.tsv").open() as stream:
            rows = csv.DictReader(stream, delimiter="\t")
            found = False
            for row in rows:
                if row["original"] == args.name:
                    print("{project} {module}:{line} → {suggestion} ({basis}, "
                          "{comparison}:{comparisonLine})".format_map(row))
                    found = True
            if not found:
                parser.error(f"No recorded comparisons for {args.name}")
        return
    rows = list(indexed_rows())
    if args.copies or args.read:
        project, module = args.copies or args.read[1:]
        matches = [r for r in rows if (r["project"], r["module"]) == (project, module)]
        if not matches:
            parser.error(f"Unknown module {project} {module}")
        if args.read:
            for _, source in verified_sources(Path(args.read[0]), matches):
                sys.stdout.buffer.write(source)
            return
        for row in rows:
            if row["sha256"] == matches[0]["sha256"]:
                print(row["archive"], source_path(row))
        return
    print(f"{len(rows):,} paths in {len({r['project'] for r in rows})} projects")
    print(f"{len({r['sha256'] for r in rows}):,} distinct contents by SHA-256")
    print(f"{sum(int(r['lines']) for r in rows):,} lines including repeated files")


if __name__ == "__main__":
    main()
