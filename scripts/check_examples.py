"""Replay the Check*.lean files in a teaching example under lake env."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from inventory import IMPORT

ROOT = Path(__file__).resolve().parents[1]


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
        for _, raw in IMPORT.findall(file.read_bytes()):
            name = raw.decode()
            head = name.split(".")[0]
            if head in {"P", "Q", "R", "Statements", "RationalAbc", "Mathlib"}:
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
            output = Path(directory) / file.relative_to(root).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            print("Checking", file.relative_to(ROOT), flush=True)
            subprocess.run(["lean", "-R", str(root), "-DautoImplicit=false",
                            "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
                            "-o", str(output), str(file)],
                           cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("example", choices=examples(ROOT))
    parser.add_argument("--plan", action="store_true", help="list the build inputs without running Lean")
    args = parser.parse_args()
    targets, files = plan(ROOT / args.example)
    if args.plan:
        print(*targets, *(file.relative_to(ROOT) for file, _ in files), sep="\n")
        return
    if not os.environ.get("LEAN_PATH"):
        parser.error("Use lake env python3 scripts/check_examples.py " + args.example)
    if targets:
        subprocess.run(["lake", "build", *("+" + name for name in targets)], cwd=ROOT, check=True)
    replay(files)


if __name__ == "__main__":
    main()
