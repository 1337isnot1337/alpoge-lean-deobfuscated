"""Propose extra identifier hints by matching declaration blocks to public statements.

Run python3 scripts/align.py ARITHMETIC_DIRECTORY data
Matches are textual evidence only. A hint describes the linked source occurrence.
"""
import csv
import gzip
import hashlib
import re
import sys
from collections import defaultdict
from pathlib import Path

DECL = re.compile(
    rb"^(?:(?:noncomputable|private|public|protected) )*"
    rb"(?:def|abbrev|structure|inductive|class) [^\n]*(?:\n[ \t]+[^\n]*)*", re.M
)
WORD = re.compile(rb"[A-Za-z_][A-Za-z_0-9'!?]*")
CODE = re.compile(rb"[wv][0-9]{6}")


def representatives(root, data):
    paths = defaultdict(list)
    with gzip.open(data / "source-files.tsv.gz", "rt") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            paths[row["sha256"]].append((row["project"], row["module"]))

    # Read public statements before looking for matches in proof modules.
    for public in [True, False]:
        for digest, keys in paths.items():
            project, module = keys[0]
            if module.startswith("Statements.") != public:
                continue
            path = root / project / "src" / (module.replace(".", "/") + ".lean")
            raw = path.read_bytes()
            if hashlib.sha256(raw).hexdigest() != digest:
                raise ValueError(f"Source differs at {path}")
            yield raw, keys, public


def bindings(code, words):
    mapping = {}
    for old, new in zip(WORD.findall(code), WORD.findall(words), strict=True):
        if old == new:
            continue
        if not CODE.fullmatch(old) or CODE.fullmatch(new):
            return {}
        if mapping.setdefault(old.decode(), new.decode()) != new.decode():
            return {}
    return mapping


def collect(root, data):
    public = defaultdict(list)
    for raw, keys, is_public in representatives(root, data):
        if is_public and "Proved" in keys[0][1]:
            continue
        for decl in DECL.finditer(raw):
            body = b" ".join(decl.group().split())
            # Keep punctuation, numbers, spacing and non-ASCII characters.
            shape = tuple(WORD.split(body))
            if is_public:
                for project, module in keys:
                    line = raw.count(b"\n", 0, decl.start()) + 1
                    public[project, shape].append((module, line, body))
                continue
            for project, module in keys:
                for target, line, words in public.get((project, shape), ()):
                    mapping = bindings(body, words)
                    if not mapping:
                        continue
                    start = raw.count(b"\n", 0, decl.start()) + 1
                    evidence = (project, module, start, target, line)
                    yield mapping, evidence


def hints(root, data):
    codes = defaultdict(set)
    labels = defaultdict(set)
    known = set()
    with (data / "names.tsv").open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            old = row["internal"].split(".")
            new = row["public"].split(".")[1:]
            for code, name in zip(old, new, strict=True):
                known.add(code)
                codes[code].add(name)
                labels[name].add(code)

    strongest = {}
    for mapping, evidence in collect(root, data):
        for code, name in mapping.items():
            codes[code].add(name)
            labels[name].add(code)
            # Prefer blocks corroborated by multiple distinct substitutions.
            pair = (code, name)
            score = len(mapping)
            if score >= 3 and score > strongest.get(pair, (0,))[0]:
                strongest[pair] = (score, *evidence)

    for (code, name), evidence in sorted(strongest.items()):
        if code in known or name == "Statement":
            continue
        if len(codes[code]) == 1 and len(labels[name]) == 1:
            yield code, name, *evidence


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["code", "hint", "substitutions", "project", "module", "line",
                     "public_module", "public_line"])
    writer.writerows(hints(*map(Path, sys.argv[1:])))
