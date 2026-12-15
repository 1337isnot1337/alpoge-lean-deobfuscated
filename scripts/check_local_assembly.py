"""Check the local assembly source map and replay the threshold and comparison helpers."""
import argparse
import csv
from pathlib import Path
import re
import subprocess

from check_abc import CHECK_PAIRS, ROOT, checked_pairs, original


MODULES = ("P.M86419", "P.M77216")
TABLE = "local-assembly.tsv"
# Local binders have no declaration rows in the source map.
LOCAL_NAMES = {"hRealize": "w499190", "hJoint": "w263609", "hdepth": "w578199", "hne": "w713276"}
# The probability and normalization calculations were extracted into standalone theorems.
ADAPTED = {"w788938", "w081014"}
HELPERS = {
    "w816255", "w376082", "w592518", "w417832", "w344028", "w315453", "w139220",
    "w181059", "w748880", "w548846", "w523688",
}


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
        if old in HELPERS:
            selected.append(pair)
    if len(selected) != len(HELPERS):
        raise SystemExit("Incomplete local assembly comparison")
    print(f"Checked {len(rows)} local assembly source pairs")
    return selected


def comparison_helpers(directory):
    """Supply the Witt polynomials, words and constraints used before the geometric argument."""
    def part(module, *ranges, close=""):
        text = original(directory, module, *ranges)
        text = re.sub(r"^noncomputable section\n", "", text, flags=re.M)
        return f"-- {module}\nsection\n{text}\n{close}\nend"

    reading = (ROOT / "Integration/CombineLocalBounds.lean").read_text(encoding="utf-8")
    # The subsequent Prime section needs the full geometric point. Open only
    # the aliases used by the two sections replayed here.
    helpers = reading[reading.index("section Spaces"):reading.index("end Words") + len("end Words")]
    return "\n".join([
        part("P.M36453", (7, 41), (43, 95), (106, 106)),
        part("P.M31764", (8, 11), (14, 14), (167, 167)),
        part("P.M28137", (8, 11), (87, 93), close="end ring\nend w357961.w560388.w846893"),
        part("P.M14500", (7, 10), (24, 24), (32, 41), close="end w357961.w560388.w846893.w711854"),
        part("P.M44118", (8, 24), (63, 74), close="end w357961.w560388.w846893"),
        part("P.M41727", (11, 35), (63, 68), (104, 104), (147, 150), (172, 172)),
        part("P.M56484", (7, 9), (15, 26), (121, 121)),
        part("P.M38138", (8, 8), (13, 13), (48, 50), close="end w439130.G"),
        "open w357961 w357961.w560388.w846893 w357961.w560388.w779380\nopen w357961.w560388 (w689164)",
        part("P.M67108", (18, 18), (25, 31), (52, 52), (99, 99)),
        part("P.M31216", (10, 13), (15, 15), (62, 63), (111, 113), (117, 123), (154, 154)),
        part("P.M04007", (8, 11), (15, 15), (197, 206), (218, 218), (220, 220), (226, 226)),
        part("P.M77216", (4, 9), (11, 64), (252, 252)),
        """
namespace RationalAbcReading.Original
open w439130 w439130.w873140
open w357961.w560388 renaming w689164 → Word
open w357961.w560388.w779380 renaming w646443 → ResidueField
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx, w664217 → integerPoint,
  w271546 → weightAtMost, w240864 → truncatedSpace, w084218 → vanishingSpace,
  w606670 → mem_weightAtMost, w516864 → mem_truncatedSpace, w230301 → mem_aboveWeight
open w439130 renaming w667447 → Constraint
open w439130.w873140 renaming w213154 → thresholdJoin, w300223 → shrinkConstraint,
  w451021 → polynomialConstraint, v732368 → admissible
""",
        helpers,
        "end RationalAbcReading.Original",
    ])


def comparisons(directory):
    pairs = check_sources(lambda module: original(directory, module))
    # Replay the threshold helpers first, then the polynomial and word arguments.
    # The other lattice inputs must still be compiled in the original project.
    reading = (ROOT / "Integration/ThresholdExtension.lean").read_text(encoding="utf-8")
    with (ROOT / "data" / TABLE).open(encoding="utf-8", newline="") as stream:
        weights = next(r for r in csv.DictReader(stream, delimiter="\t")
                       if r["source_name"].endswith(".w181059"))
    return "\n".join([
        "import RationalAbc\nimport Lean",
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
        comparison_helpers(directory),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
        """
run_cmd do
  for decl in [``RationalAbcReading.LocalEstimate.pair_threshold_tail,
      ``RationalAbcReading.LocalEstimate.normalization_parameters,
      ``RationalAbcReading.LocalEstimate.scale_from_normalization,
      ``RationalAbcReading.LocalEstimate.normalize_relative_upper,
      ``RationalAbcReading.LocalEstimate.normalize_relative_lower] do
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
    subprocess.run(["lake", "build", "RationalAbc"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8", cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
