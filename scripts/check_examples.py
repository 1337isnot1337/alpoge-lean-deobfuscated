"""Replay the Check*.lean files in a teaching example under lake env."""
import argparse
from hashlib import sha256
from graphlib import TopologicalSorter
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from inventory import IMPORT, strip_comments
from workers import run_each

ROOT = Path(__file__).resolve().parents[1]


def imports(source):
    """Ignore apparent imports inside Lean comments, including nested module docs."""
    # Drop a leading, unnested reading header, including any example imports
    # inside it. Other block comments still go through the nested parser.
    if source.startswith(b"/-"):
        end = source.find(b"-/\n", 2)
        if end >= 0 and b"/-" not in source[2:end] and b"-/" not in source[2:end]:
            source = source[end + 3:]
    matches = list(IMPORT.finditer(source))
    if matches and b"/-" in source[:matches[-1].start()]:
        header = source[:matches[-1].end()].decode()
        matches = IMPORT.finditer(strip_comments(header).encode())
    return [match[2].decode() for match in matches]


def examples(root):
    return sorted({f.parent.relative_to(root).as_posix()
                   for pattern in ("*/Check*.lean", "Notes/*/Check*.lean")
                   for f in root.glob(pattern)})


def plan(directory):
    """Follow the local imports of every check, including private import-all tests."""
    waiting = sorted(directory.glob("Check*.lean"))
    if not waiting:
        raise ValueError(f"No Check*.lean files in {directory.name}")
    # The object path must match the full module name in each Lean import.
    base = directory.parent
    if base.name == "Notes":
        base = base.parent
    prefix = directory.relative_to(base).parts[0]
    roots = {f: base for f in waiting}
    graph = {}
    targets = set()
    while waiting:
        file = waiting.pop()
        if file in graph:
            continue
        graph[file] = []
        for name in imports(file.read_bytes()):
            head = name.split(".")[0]
            if head in {"P", "Q", "R", "Statements", "RationalAbc", "EffectiveRoth", "EffectiveSubspace", "Mathlib", "Batteries"}:
                targets.add(name)
            elif head not in {"Lean", "Init", "Std"}:
                path = Path(*name.split(".")).with_suffix(".lean")
                root = base if head == prefix else directory
                source = root / path
                roots[source] = root
                if not source.is_file():
                    raise ValueError(f"Missing import {name} in {file.name}")
                graph[file].append(source)
                waiting.append(source)
    return sorted(targets), [(f, roots[f]) for f in TopologicalSorter(graph).static_order()]


def replay(files):
    # Keep the check's fresh .oleans ahead of any objects from previous experiments.
    with TemporaryDirectory() as directory:
        env = os.environ.copy()
        env["LEAN_PATH"] = directory + os.pathsep + env["LEAN_PATH"]
        for file, root in files:
            # Lean can otherwise turn a missing proof into a successful replay.
            text = file.read_text(encoding="utf-8")
            if "warn.sorry" in text and re.search(
                    r"(?:^|\bin)\s*set_option\s+warn\.sorry\s+false\b", strip_comments(text), re.M):
                raise ValueError(f"{file.relative_to(ROOT)} disables warn.sorry")
            output = Path(directory) / file.relative_to(root).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            print("Checking", file.relative_to(ROOT), flush=True)
            subprocess.run(["lean", "--error=hasSorry", "-R", str(root), "-DautoImplicit=false",
                            "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
                            "-o", str(output), str(file)],
                           cwd=ROOT, env=env, check=True)


def fingerprint(directory):
    """Record the exact local proofs, comparison files and transitive library imports."""
    pending, files = plan(directory)
    inputs = {file: sha256(file.read_bytes()).digest() for file, _ in files}
    while pending:
        name = pending.pop()
        head = name.split(".")[0]
        if head in {"Mathlib", "Batteries", "Lean", "Init", "Std"}:
            continue
        base = ROOT / "Edition" if head in {"P", "Q", "R", "Statements"} else ROOT
        source = base / Path(*name.split(".")).with_suffix(".lean")
        if source not in inputs:
            data = source.read_bytes()
            inputs[source] = sha256(data).digest()
            pending.extend(imports(data))
    for key in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        inputs[ROOT / key] = sha256((ROOT / key).read_bytes()).digest()
    digest = sha256()
    for source in sorted(inputs):
        digest.update(source.relative_to(ROOT).as_posix().encode() + b"\0")
        digest.update(inputs[source])
    return digest.hexdigest()


def read_records():
    lines = (ROOT / "data/example-checks.tsv").read_text().splitlines()
    if not lines or lines[0] != "example\tinputs_sha256":
        raise ValueError("Missing example check header")
    records = dict(line.split("\t") for line in lines[1:])
    if len(records) != len(lines) - 1:
        raise ValueError("Duplicate example checks")
    return records


def check_records():
    records = read_records()
    folders = examples(ROOT)

    def check(name):
        if name not in folders or fingerprint(ROOT / name) != records[name]:
            raise ValueError(f"Stale example check for {name}. Review the changes and replay with --record.")

    run_each(check, records)
    return len(records)


def record(name, before):
    if not before or fingerprint(ROOT / name) != before:
        raise ValueError(f"Inputs changed while checking {name}")
    records = read_records()
    records[name] = before
    lines = ["example\tinputs_sha256", *(f"{k}\t{v}" for k, v in sorted(records.items()))]
    (ROOT / "data/example-checks.tsv").write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=examples(ROOT))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", action="store_true", help="record a successful replay for these inputs")
    mode.add_argument("--plan", action="store_true", help="list the build inputs without running Lean")
    args = parser.parse_args()
    before = fingerprint(ROOT / args.example) if args.record else None
    targets, files = plan(ROOT / args.example)
    if args.plan:
        print(*targets, *(file.relative_to(ROOT) for file, _ in files), sep="\n")
        return
    if not os.environ.get("LEAN_PATH"):
        parser.error("Use lake env python3 scripts/check_examples.py " + args.example)
    if targets:
        subprocess.run(["lake", "build", *("+" + name for name in targets)], cwd=ROOT, check=True)
    replay(files)
    if args.record:
        record(args.example, before)


if __name__ == "__main__":
    main()
