"""Check the local assembly source map and replay the standalone threshold calculations."""
import argparse
import csv
from pathlib import Path
import re
import subprocess

from check_abc import CHECK_PAIRS, ROOT, checked_pairs, original


MODULES = ("P.M86419",)
TABLE = "local-assembly.tsv"
# Local binders have no declaration rows in the source map.
LOCAL_NAMES = {"hRealize": "w499190", "hJoint": "w263609"}
# The probability calculation in this proof was extracted into a standalone theorem.
ADAPTED = {"w788938"}
ARITHMETIC = {"w181059", "w748880", "w548846", "w523688"}


def declaration(text, line):
    """These files indent each continuation and start the next command in column one."""
    lines = text.splitlines()
    result = [lines[line - 1]]
    for row in lines[line:]:
        if row and not row[0].isspace():
            break
        if not row.lstrip().startswith("--"):
            result.append(row)
    return "\n".join(result).strip().removeprefix("private ")


def restore(text, inverse):
    """Restore individual identifiers, leaving operator and punctuation tokens intact."""
    return re.sub(r"\b[A-Za-z_][A-Za-z_0-9]*\b", lambda m: inverse.get(m[0], m[0]), text)


def comparable(text, adapted):
    """For explicitly adapted proofs compare the entire statement through the opening by."""
    if not adapted:
        return text.split()
    proof = re.search(r" := by$", text, re.M)
    if not proof:
        raise SystemExit("Missing proof boundary in adapted theorem")
    return text[:proof.end()].split()


def check_sources(source):
    pairs = checked_pairs(source, TABLE, MODULES)
    with (ROOT / "data" / TABLE).open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    texts = {path: (ROOT / path).read_text(encoding="utf-8") for path in {r["reading_file"] for r in rows}}
    inverse = dict(LOCAL_NAMES)
    for row in rows:
        inverse[row["reading_name"].split(".")[-1]] = row["source_name"].split(".")[-1]
    for text in texts.values():
        aliases = "\n".join(re.findall(r"^open [\w.]+ renaming .*(?:\n  .*)*", text, re.M))
        for old, new in re.findall(r"\b([wv]\d{6}) → (\w+)", aliases):
            if inverse.setdefault(new, old) != old:
                raise SystemExit(f"Ambiguous reading name {new}")
    originals = {module: source(module) for module in MODULES}
    selected = []
    for row, pair in zip(rows, pairs, strict=True):
        old = row["source_name"].split(".")[-1]
        before = declaration(originals[row["source_module"]], int(row["source_line"]))
        after = declaration(texts[row["reading_file"]], int(row["reading_line"]))
        adapted = old in ADAPTED
        if comparable(before, adapted) != comparable(restore(after, inverse), adapted):
            raise SystemExit(f"Unexpected change to {old} at {row['reading_file']}:{row['reading_line']}")
        if old in ARITHMETIC:
            selected.append(pair)
    if len(selected) != len(ARITHMETIC):
        raise SystemExit("Incomplete threshold comparison")
    print(f"Checked {len(rows)} local assembly source pairs")
    return selected


def comparisons(directory):
    pairs = check_sources(lambda module: original(directory, module))
    # Only the level selector and the paired variance calculation are needed here.
    # The other lattice inputs must still be compiled in the original project.
    reading = (ROOT / "Integration/ThresholdExtension.lean").read_text(encoding="utf-8")
    with (ROOT / "data" / TABLE).open(encoding="utf-8", newline="") as stream:
        weights = next(r for r in csv.DictReader(stream, delimiter="\t")
                       if r["source_name"].endswith(".w181059"))
    return "\n".join([
        "import RationalAbc.LocalEstimate.ThresholdRegression\nimport Lean",
        "open scoped NNReal BigOperators\nnoncomputable section",
        "namespace w357961.w560388.w779380.w049257",
        "variable {τ : Type} [Fintype τ] [DecidableEq τ]",
        original(directory, "P.M43550", (14, 14)),
        "end w357961.w560388.w779380.w049257",
        "variable {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {κ : ℝ}",
        "namespace w439130.w873140\nopen w357961.w560388.w779380.w049257",
        original(directory, "P.M86419", (85, 86), (101, 109), (147, 153)),
        "end w439130.w873140",
        "namespace RationalAbcReading.Original",
        "open w357961.w560388.w779380.w049257 renaming w174216 → levelSelector",
        "private " + declaration(reading, int(weights["reading_line"])),
        "end RationalAbcReading.Original",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
        """
run_cmd do
  let decl := ``RationalAbcReading.LocalEstimate.pair_threshold_tail
  let axioms ← Lean.collectAxioms decl
  unless axioms.all [``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "{decl} depends on unexpected axioms {axioms}"
  Lean.logInfo m!"{decl} uses {axioms}"
""",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    code = comparisons(args.directory)
    subprocess.run(["lake", "build", "RationalAbc.LocalEstimate.ThresholdRegression"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8", cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
