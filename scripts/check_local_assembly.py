"""Check the local assembly source map and replay the threshold and comparison helpers."""
import argparse
import csv
from pathlib import Path
import re
import subprocess

from check_abc import CHECK_PAIRS, ROOT, checked_pairs, declarations, integration_proof, original


MODULES = ("P.M86419", "P.M77216", "P.M57609")
TABLE = "local-assembly.tsv"
# Local binders have no declaration rows in the source map.
LOCAL_NAMES = {
    "P.M86419": {"hRealize": "w499190", "hJoint": "w263609"},
    "P.M77216": {"hdepth": "w578199", "hne": "w713276"},
    "P.M57609": {
        "extend": "w281695", "uniform": "w247121", "approximate": "w582376", "slab": "w721853",
        "weight": "w278090", "threshold": "w305471", "low": "w061424", "transfer": "w300223",
        "hWeight": "hf", "hThreshold": "hn", "hWord": "hw",
    },
}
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
    check_application(source)
    pairs = checked_pairs(source, TABLE, MODULES)
    with (ROOT / "data" / TABLE).open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    texts = {path: (ROOT / path).read_text(encoding="utf-8") for path in {r["reading_file"] for r in rows}}
    names = {}
    for row in rows:
        names[row["reading_name"].split(".")[-1]] = row["source_name"].split(".")[-1]
    inverses = {}
    for path, text in texts.items():
        inverse = inverses[path] = names.copy()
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
        inverse = inverses[row["reading_file"]] | LOCAL_NAMES[row["source_module"]]
        adapted = old in ADAPTED
        if comparable(before, adapted) != comparable(restore(after, inverse), adapted):
            raise SystemExit(f"Unexpected change to {old} at {row['reading_file']}:{row['reading_line']}")
        if old in HELPERS:
            selected.append(pair)
    if len(selected) != len(HELPERS):
        raise SystemExit("Incomplete local assembly comparison")
    print(f"Checked {len(rows)} local assembly source pairs")
    return selected


def check_application(source):
    """P.M02305 supplies all 24 proofs to the constructor, in the order checked here."""
    file = "Integration/LocalEstimate.lean"
    with (ROOT / "data/name-evidence.tsv").open(encoding="utf-8", newline="") as stream:
        rows = [row for row in csv.DictReader(stream, delimiter="\t")
                if row["comparison"] == file and row["module"] == "P.M02305"]
    inverse = {row["suggestion"]: row["original"] for row in rows}
    entry, = [row for row in rows if row["basis"] == "declaration"]
    before = declaration(source("P.M02305"), int(entry["line"]))
    after = declaration((ROOT / file).read_text(encoding="utf-8"), int(entry["comparisonLine"]))
    check_arguments(before, after, inverse)


def check_arguments(before, after, inverse):
    _, constructor, arguments = before.partition("@w810608")
    if not constructor or len(arguments.split()) != 24 or before.split() != restore(after, inverse).split():
        raise SystemExit("The local constructor arguments differ from P.M02305")


def abstract_constructor(file, text, namespace, target, height):
    """Check the logical argument with the first 23 propositions universally quantified."""
    items = [(name.split(".")[-1], declaration(text, int(line)))
             for line, (_, name) in declarations(file, text).items()]
    if len(items) != 35:
        raise SystemExit(f"Expected the 34 inputs and the constructor in {file}")
    # The final eleven definitions are implications between the first 23
    # predicates and the target. Notation keeps their dependence on the
    # section variables without adding arguments to the proof text.
    base = " ".join(name for name, _ in items[:23])
    lines = [
        f"namespace {namespace}", f"variable ({base} : Prop)",
        f"variable ({target} : (ℕ → ℕ → ℕ → ℕ) → Prop) ({height} : ℕ → ℕ → ℕ → ℕ)",
    ]
    for name, body in items[23:-1]:
        head, sep, rhs = body.partition(":=")
        if not sep or head.split() != ["def", name, ":", "Prop"]:
            raise SystemExit(f"Unexpected input declaration {name}")
        lines.append(f'local notation "{name}" => ({" ".join(rhs.split())})')
    lines.extend([items[-1][1], f"end {namespace}"])
    return "\n".join(lines)


def constructor_comparison(directory):
    file = "Integration/LocalEstimateInputs.lean"
    return "\n".join([
        abstract_constructor("P.M57609", original(directory, "P.M57609"),
                             "ArchivedAssembly", "w779380", "w885786"),
        abstract_constructor(file, (ROOT / file).read_text(encoding="utf-8"),
                             "ReadingAssembly", "LocalEstimateAt", "originalAuxiliaryHeight"),
        CHECK_PAIRS.replace("PAIRS", "(`ArchivedAssembly.w810608, `ReadingAssembly.assembleLocalEstimate)"),
    ])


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
        part("P.M41727", (11, 35), (63, 68), (104, 104), (147, 156), (170, 172)),
        part("P.M56484", (7, 9), (15, 26), (121, 121)),
        part("P.M38138", (8, 8), (13, 13), (48, 50), close="end w439130.G"),
        "open w357961 w357961.w560388.w846893 w357961.w560388.w779380\nopen w357961.w560388 (w689164)",
        part("P.M67108", (18, 18), (25, 31), (52, 52), (99, 99)),
        part("P.M31216", (10, 13), (15, 15), (62, 63), (111, 113), (117, 123), (154, 154)),
        part("P.M04007", (8, 11), (15, 15), (197, 206), (218, 218), (220, 220), (226, 226)),
        part("P.M77216", (4, 9), (11, 64), (252, 252)),
        # The five fields of the archived length comparison use the
        # truncated constraints, the leaf count and the residue field.
        part("P.M13756", (16, 16), (18, 20), (334, 334)),
        part("P.M35199", (3, 6), (33, 46)),
        part("P.M52671", (11, 11), (14, 17), close="end w357961.w560388.w779380"),
        "open w357961.w080701 (w702044)",
        part("P.M67108", (18, 18), (25, 26), (37, 52), (99, 99)),
        # Read the original factor lists, well-formedness and data.
        # Their inductive types differ from the standalone types.
        part("P.M56484", (9, 10), (13, 13), (37, 76), (121, 121)),
        part("P.M44363", (10, 10), (14, 23), close="end w439130.E"),
        part("P.M64596", (4, 6), (59, 66), close="end w439130.E.w541061"),
        part("P.M67108", (18, 18), (25, 26), (35, 35), (52, 52), (63, 68), (84, 84), (99, 99)),
        part("P.M69332", (4, 6), close="end w403962"),
        part("P.M54950", (9, 9), (15, 15), close="end w439130.E.w969710"),
        part("P.M12451", (5, 7), (10, 11), (17, 18), close="end w439130.w873140"),
        integration_proof("LocalWords") + "\nend",
        integration_proof("LengthBounds") + "\nend",
        integration_proof("RawRules") + "\nend",
        """
namespace RationalAbcReading.Original
open Preliminary UniformTransfer
example : w439130.w873140.w257939 = explicitGrowth := rfl
example : w439130.w873140.w675897 := intermediateScaleBound
example (D : WordLengthModel) (bounds : D.Estimate) (rules : D.RuleEstimate w439130.w873140.w257939)
    (hRec : GridExtension recursiveGridBound) (hGrid : GridExtension factorialGridBound) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope explicitGrowth) :=
  uniform_prime_selection_of_rules D.toReading (D.read_estimate bounds) (D.read_ruleEstimate rules)
    hRec hGrid pointwise_transfer_holds
end RationalAbcReading.Original
""",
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
        constructor_comparison(directory),
        comparison_helpers(directory),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
        """
run_cmd do
  for decl in [``ReadingAssembly.assembleLocalEstimate,
      ``RationalAbcReading.Original.read_writeConstraints,
      ``RationalAbcReading.Original.write_readConstraints,
      ``RationalAbcReading.Original.read_lengthBounds,
      ``RationalAbcReading.Original.read_scaled_lengthBounds,
      ``RationalAbcReading.Original.WordLengthModel.read_estimate,
      ``RationalAbcReading.Original.write_wellFormed,
      ``RationalAbcReading.Original.write_admissible,
      ``RationalAbcReading.Original.read_ruleInequalities,
      ``RationalAbcReading.Original.WordLengthModel.read_ruleEstimate,
      ``RationalAbcReading.LocalEstimate.pair_threshold_tail,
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
