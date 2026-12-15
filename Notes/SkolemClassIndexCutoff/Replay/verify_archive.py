"""Replay authenticated project-03 snippets without checking in original Lean text."""
import argparse
from hashlib import sha1, sha256
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parents[3]
TOPIC = ROOT / "Notes" / "SkolemClassIndexCutoff"
REPLAY = TOPIC / "Replay"
GENERATED = Path("Notes/SkolemClassIndexCutoff/Replay/OriginalPassages.lean")
RECIPE = "OriginalPassages.recipe"
CHECK = "CheckArchive.lean"

ARCHIVE = ("https://raw.githubusercontent.com/Deicyde/alpoge-dec14/"
           "e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/")
# Complete-file byte size, Git blob ID and SHA-256, not just excerpt hashes.
MEMBERS = {
    "M28172": (4631, "634b6b0398af3c4313d53d8a594cf6586c4ce184",
        "3dcbd9f101fd8b9fb4652ec9dc44858c7cd314c852c95a4aed332a6f0c8b0e7d"),
    "M37901": (3834, "b2c570378741995ad5160c1f0c613603f651d089",
        "ba6ab675b748307f35423396f6fc2a004541b5f2ea9901c5369d23b3053f2c48"),
    "M40951": (1938, "2f8ac3ee8be5a0d5d3d30354a2f3bc2be88b755e",
        "a4ad085f656d5fc9fd10e7c1c2b86caa8fb0f00cbbf35d6eda5719f13811e116"),
    "M44426": (8504, "be5a05d48885412e957a268bf74fe181c9b80878",
        "73d38211439087192b5a7391463960f174ba27d8f33921b5b24eb020cb9c1ded"),
    "M47247": (4713, "fa494d0c780dc928f7b16b21c9beb46e6d1933c1",
        "f4bb2b8fe592251d66535256e8f2c6b92c3b642dc0c11ea35d172454dfd34d19"),
    "M55551": (2776, "dd127754d6ed838c52f5cc72245387aec1983909",
        "b41e3f7104ed10cd995aa4ac217b4904e6e1d565d21c5a6cc6bc692c9344dcff"),
    "M75280": (6736, "72eb2db6f0da4ad18d1abb75193a4d684ec691af",
        "de073d6569dc7c9160a14b77bf177397c93133b3329d7b3a0aeac7a5f991d8e0"),
    "M97121": (2335, "b0dcd64ddcb903f011b3eb34e6a71fb08190f4f8",
        "f0c6d84e5fb75bdfaa2096a8ea899ce8a8b90520d503f71314f916370db106d9"),
}
SLICES = (
    ("M47247", 10, 21),
    ("M44426", 86, 96),
    ("M44426", 99, 99),
    ("M44426", 139, 141),
    ("M44426", 144, 144),
    ("M37901", 68, 68),
    ("M40951", 17, 21),
    ("M40951", 26, 43),
    ("M75280", 73, 79),
    ("M97121", 10, 49),
    ("M55551", 10, 68),
    ("M28172", 18, 23),
    ("M28172", 46, 54),
    ("M28172", 46, 49),
    ("M28172", 55, 86),
    ("M28172", 46, 86),
)

PARTS = {
    "Arithmetic_part4of14.tar.gz": ("M28172", "M37901", "M40951", "M44426", "M47247", "M55551"),
    "Arithmetic_part5of14.tar.gz": ("M75280", "M97121"),
}
HOLE = re.compile(rb"^-- ARCHIVE SLICE (M\d{5}):(\d+)-(\d+)\n", re.M)


def authenticate(name, raw):
    size, blob, digest = MEMBERS[name]
    if len(raw) != size or sha256(raw).hexdigest() != digest:
        raise ValueError(f"{name}: wrong complete archive member")
    if sha1(f"blob {size}\0".encode() + raw).hexdigest() != blob:
        raise ValueError(f"{name}: wrong Git blob")
    return raw.splitlines(keepends=True)


def from_tarballs(directory):
    stamps = {
        name: digest
        for digest, name in (line.split() for line in (ROOT / "data/tarballs.sha256").read_text().splitlines())
    }
    found = {}
    for part, names in PARTS.items():
        expected = {f"Arithmetic/project-03/src/P/{name}.lean": name for name in names}
        with (directory / part).open("rb") as stream:
            digest = sha256()
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
            if digest.hexdigest() != stamps[part]:
                raise ValueError(f"{part}: wrong complete tarball SHA-256")
            stream.seek(0)
            with tarfile.open(fileobj=stream, mode="r|gz") as archive:
                for entry in archive:
                    if entry.name not in expected:
                        continue
                    name = expected[entry.name]
                    if name in found or not entry.isfile():
                        raise ValueError(f"{part}: invalid or duplicate member {entry.name}")
                    body = archive.extractfile(entry)
                    if body is None:
                        raise ValueError(f"{part}: cannot read {entry.name}")
                    with body:
                        found[name] = body.read(MEMBERS[name][0] + 1)
    return found


def source_members(args):
    if args.archive_dir:
        return from_tarballs(args.archive_dir)
    found = {}
    for name, (size, _, _) in MEMBERS.items():
        filename = f"{name}.lean"
        if args.fetch:
            with urlopen(ARCHIVE + filename, timeout=30) as stream:
                found[name] = stream.read(size + 1)
        else:
            with (args.source_dir / filename).open("rb") as stream:
                found[name] = stream.read(size + 1)
    return found


def render(recipe, members):
    if set(members) != set(MEMBERS):
        raise ValueError("Incomplete set of original archive members")
    lines = {name: authenticate(name, body) for name, body in members.items()}
    if b"-- ARCHIVE BEGIN " in recipe or b"-- ARCHIVE END\n" in recipe:
        raise ValueError("Recipe must contain no pasted archive blocks")
    matches = list(HOLE.finditer(recipe))
    found = tuple((m[1].decode(), int(m[2]), int(m[3])) for m in matches)
    if found != SLICES or recipe.count(b"\n-- ARCHIVE SLICE ") != len(SLICES):
        raise ValueError("Wrong set or order of recipe holes")

    def fill(marker):
        name, first, last = marker[1].decode(), int(marker[2]), int(marker[3])
        source = b"".join(lines[name][first - 1:last])
        if first < 1 or last < first or last > len(lines[name]) or not source.endswith(b"\n"):
            raise ValueError(f"{name}:{first}–{last}: invalid archive range")
        return f"-- ARCHIVE BEGIN {name}:{first}-{last}\n".encode() + source + b"-- ARCHIVE END\n"

    return HOLE.sub(fill, recipe)


def compile_lean(paths, objects):
    env = os.environ.copy()
    env["LEAN_PATH"] = str(objects) + os.pathsep + env["LEAN_PATH"]
    for source, base in paths:
        relative = source.relative_to(base)
        output = objects / relative.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {relative}", flush=True)
        subprocess.run(["lean", "-R", str(base), "-DautoImplicit=false",
                        "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
                        "-o", str(output), str(source)],
                       cwd=ROOT, env=env, check=True)


def replay_input_digest(stock_digest, recipe, checker, generated):
    digest = sha256(b"skolem-class-index-archive-replay-v1\0")
    digest.update(bytes.fromhex(stock_digest))
    for label, body in ((RECIPE, recipe), (CHECK, checker), (GENERATED.as_posix(), generated),
                        (Path(__file__).name, Path(__file__).read_bytes())):
        digest.update(label.encode() + b"\0" + sha256(body).digest())
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--archive-dir", type=Path, help="directory with the official parts 4 and 5")
    source.add_argument("--source-dir", type=Path, help="unpacked Arithmetic/project-03/src/P")
    source.add_argument("--fetch", action="store_true", help="read pinned public mirror bytes")
    parser.add_argument("--plan", action="store_true", help="list precise Mathlib targets and local files")
    parser.add_argument("--verify-only", action="store_true", help="authenticate and render in memory without Lean")
    args = parser.parse_args()
    if args.plan and (args.verify_only or args.archive_dir or args.source_dir or args.fetch):
        parser.error("--plan is not a replay")
    if not args.plan and not (args.archive_dir or args.source_dir or args.fetch):
        parser.error("Choose --archive-dir, --source-dir or --fetch")

    sys.path.insert(0, str(ROOT / "scripts"))
    import check_examples

    existing_targets, teaching_files = check_examples.plan(TOPIC)
    recipe = (REPLAY / RECIPE).read_bytes()
    compare = REPLAY / CHECK
    checker = compare.read_bytes()
    archived_targets = check_examples.imports(recipe)
    if any(not name.startswith("Mathlib.") for name in [*existing_targets, *archived_targets]):
        raise ValueError("Unexpected broad or non-Mathlib target in the focused replay")
    targets = sorted(set(existing_targets) | set(archived_targets))

    if args.plan:
        print(*targets, *(path.relative_to(ROOT) for path, _ in teaching_files),
              f"{GENERATED} (generated only in temporary directory)", compare.relative_to(ROOT), sep="\n")
        return

    generated = render(recipe, source_members(args))
    generated_digest = sha256(generated).hexdigest()
    print(f"Authenticated {len(MEMBERS)} complete members and {len(SLICES)} archive blocks: {generated_digest}",
          flush=True)
    if args.verify_only:
        return
    if not os.environ.get("LEAN_PATH"):
        parser.error("Use lake env python3 Notes/SkolemClassIndexCutoff/Replay/check_archive.py")

    stock = check_examples.fingerprint(TOPIC)
    replay_digest = replay_input_digest(stock, recipe, checker, generated)
    subprocess.run(["lake", "build", *("+" + name for name in targets)], cwd=ROOT, check=True)
    with TemporaryDirectory(prefix="skolem-class-index-") as work:
        work = Path(work)
        staged = work / "sources"
        original = staged / GENERATED
        original.parent.mkdir(parents=True)
        original.write_bytes(generated)
        compile_lean([*teaching_files, (original, staged), (compare, ROOT)], work / "objects")

    if (check_examples.fingerprint(TOPIC) != stock
            or replay_input_digest(stock, (REPLAY / RECIPE).read_bytes(), compare.read_bytes(),
                                   generated) != replay_digest):
        raise ValueError("Replay inputs changed while checking")
    print(f"Exact archive replay SHA-256 (not a stock ledger row): {replay_digest}")


if __name__ == "__main__":
    main()
