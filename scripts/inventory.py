"""Index verified upstream Lean files and find byte-identical copies across projects."""
import argparse
import csv
import gzip
import hashlib
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "data/source-files.tsv.gz"
FIELDS = ["project", "module", "archive", "lines", "sha256"]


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
                rows[key] = (name, source.count(b"\n"), hashlib.sha256(source).hexdigest())
    # Sort by digest to keep matching copies adjacent in the compressed index.
    with gzip.GzipFile(INDEX, "wb", mtime=0) as out:
        out.write(("\t".join(FIELDS) + "\n").encode())
        for key in sorted(rows, key=lambda k: (rows[k][-1], k)):
            out.write(("\t".join(map(str, (*key, *rows[key]))) + "\n").encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", type=Path, metavar="ARCHIVE_DIR")
    parser.add_argument("--copies", nargs=2, metavar=("PROJECT", "MODULE"))
    args = parser.parse_args()
    if args.rebuild:
        rebuild(args.rebuild)
    with gzip.open(INDEX, "rt") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if args.copies:
        project, module = args.copies
        matches = [r for r in rows if (r["project"], r["module"]) == (project, module)]
        if not matches:
            parser.error(f"Unknown module {project} {module}")
        for row in rows:
            if row["sha256"] == matches[0]["sha256"]:
                path = row["module"].replace(".", "/")
                print(row["archive"], f"Arithmetic/{row['project']}/src/{path}.lean")
        return
    print(f"{len(rows):,} paths in {len({r['project'] for r in rows})} projects")
    print(f"{len({r['sha256'] for r in rows}):,} distinct contents by SHA-256")
    print(f"{sum(int(r['lines']) for r in rows):,} lines including repeated files")


if __name__ == "__main__":
    main()
