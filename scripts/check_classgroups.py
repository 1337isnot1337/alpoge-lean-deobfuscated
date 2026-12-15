"""Build and audit ClassGroupsAndFields, optionally comparing the original project 11 declarations."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

import inventory

ROOT = Path(__file__).resolve().parents[1]

THEOREMS = [
    "fixedDiscriminant_subset_unramifiedOutside",
    "multiplicity_of_unramifiedOutside",
    "boundedDiscriminant_subset_iUnion",
    "nearlyLinear_of_multiplicity",
    "multiplicity_and_nearlyLinear_of_unramifiedOutside",
]

AUDIT = (
    "run_cmd do\n"
    "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]\n"
    "  for decl in ["
    + ", ".join(f"``ClassGroupsAndFieldsReading.{name}" for name in THEOREMS)
    + "] do\n"
    "    let axioms ← Lean.collectAxioms decl\n"
    "    let unexpected := axioms.filter fun ax => !allowed.contains ax\n"
    "    unless unexpected.isEmpty do\n"
    '      throwError "{decl} depends on unexpected axioms {unexpected}"\n'
    '    Lean.logInfo m!"{decl} uses {axioms}"\n'
)

MODULES = [
    "P.M51584", "P.M78240", "P.M41859", "P.M26212", "P.M23269", "P.M47634",
    "P.M50657", "P.M58567", "Statements.ClassGroupsAndFields",
]

STATEMENT = "ClassGroupsAndFields."
SIX = STATEMENT + "ExplicitBounds.CountingFieldsBounds."
FIVE = STATEMENT + "Arithmetic.Variants.ExplicitInequalities.Torsion."

PAIRS = [
    ("w702762.w061165", "EmbeddedField"),
    ("w702762.w468562", "AtMost"),
    ("w702762.w364324", "UnramifiedOutsideConjecture"),
    ("w702762.w839030", "DiscriminantMultiplicityConjecture"),
    ("w702762.w472830", "NearlyLinearConjecture"),
    ("w702762.index", "index"),
    ("w702762.w424840", "MalleUpperConjecture"),
    ("w702762.w956116", "ClassGroupTorsionConjecture"),
    ("w702762.w784930", "CutoffCountConjecture"),
    ("w403962.w290609.v555161.w467866", "embeddingIndex"),
    ("w403962.w290609.v555161.w908950", "IsInertial"),
    ("w403962.w290609.v555161.w803152", "HasPowerValuationsAwayFrom"),
    ("w403962.w290609.v555161.w546240", "DiscrDvdPow"),
    ("w403962.w290609.v555161.w313259", "RamifiedHasInertia"),
    ("w403962.w290609.v555161.w672453", "InertiaIndexPowerDvd"),
    ("w403962.w290609.v555161.w590581", "RamifiedIndexPowerDvd"),
    ("w403962.w290609.v555161.w449737", "RootExtensionDiscrSupport"),
    ("w403962.w290609.v555161.w202686", "RadicalClassesPerExtension"),
    ("w403962.w290609.v555161.w018498", "IndexPowerDvdOfInertia"),
    ("w439130.v262029.w451509.v502029.w077639", "CutoffCount"),
    ("w439130.v262029.w451509.v502029.w848634", "UnramifiedOutsideCount"),
    ("w439130.v262029.w451509.v502029.w687192", "DiscriminantMultiplicityCount"),
    ("w439130.v262029.w451509.v502029.w156827", "NearlyLinearCount"),
    ("w439130.v262029.w451509.v502029.w921125", "MalleUpperCount"),
    ("w439130.v262029.w451509.v502029.w805834", "PowerClassCount"),
    ("w439130.v262029.w451509.v502029.w547393", "ClassGroupTorsionCount"),
    ("w439130.v262029.w451509.v502029.w981089", "cutoffConstant"),
    ("w439130.v262029.w451509.v502029.w303549", "powerClassConstant"),
    ("w439130.v262029.w451509.v502029.w853757", "CutoffConstantComputable"),
    ("w439130.v262029.w451509.v502029.w067188", "PowerClassConstantComputable"),
    ("w403962.w179356.w915357.w311059", "UnramifiedOutsideOfCutoff"),
    ("w403962.w179356.w915357.w644934", "MultiplicityOfUnramifiedOutside"),
    ("w403962.w179356.w915357.w660021", "NearlyLinearOfMultiplicity"),
    ("w403962.w179356.w915357.w986494", "MalleUpperOfUnramifiedOutside"),
    ("w403962.w179356.w915357.w338001", "PowerClassOfUnramifiedOutside"),
    ("w403962.w179356.w915357.w013724", "ClassGroupTorsionOfPowerClass"),
    ("w403962.w179356.w915357.v624580.w865361", "fixedDiscriminant_subset_unramifiedOutside"),
    ("w403962.w179356.w915357.w232261", "multiplicity_of_unramifiedOutside"),
    ("w403962.w179356.w915357.w472830.w620179", "fieldsWithDiscriminant"),
    ("w403962.w179356.w915357.w472830.w364068", "boundedDiscriminant_subset_iUnion"),
    ("w403962.w179356.w915357.w643942", "nearlyLinear_of_multiplicity"),
    (STATEMENT + "AbcStatement.tower", "tower"),
    (STATEMENT + "CountingFields.Subfields", "EmbeddedField"),
    (STATEMENT + "CountingFields.AtMost", "AtMost"),
    (STATEMENT + "CountingFields.index", "index"),
    (STATEMENT + "CountingFields.UnramifiedOutsideWith", "UnramifiedOutsideUpTo"),
    (STATEMENT + "CountingFields.DiscriminantMultiplicityWith", "DiscriminantMultiplicityUpTo"),
    (STATEMENT + "CountingFields.NearlyLinearWith", "NearlyLinearUpTo"),
    (STATEMENT + "CountingFields.MalleUpperWith", "MalleUpperUpTo"),
    (STATEMENT + "CountingFields.ClassGroupTorsionWith", "ClassGroupTorsionUpTo"),
    (SIX + "AllCountsWith", "AllCountsUpTo"),
    (SIX + "TowerConstants.towerConst", "sixTowerConstant"),
    (SIX + "TowerConstants.countsSixExponentials", "CountsSixExponentials"),
    (FIVE + "UnramifiedOutsideWith", "UnramifiedOutsideCount"),
    (FIVE + "DiscriminantMultiplicityWith", "DiscriminantMultiplicityCount"),
    (FIVE + "NearlyLinearWith", "NearlyLinearCount"),
    (FIVE + "MalleUpperWith", "MalleUpperCount"),
    (FIVE + "ClassGroupTorsionWith", "ClassGroupTorsionCount"),
    (SIX + "TowerConstants.fiveExponentialsConstant", "fiveTowerConstant"),
    (SIX + "TowerConstants.CountsFiveExponentials", "CountsFiveExponentials"),
    (STATEMENT + "Statement", "ClassGroupsAndFieldsStatement"),
]

CHECK_PAIRS = """
open Lean Meta in
set_option smartUnfolding false in
run_meta do
  let pairs : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in pairs do
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    unless ← isDefEq source.type (reading.type.instantiateLevelParams reading.levelParams params) do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {pairs.size} declaration types and {definitions} definitions"
"""


def close_sections(text):
    text = re.sub(r"^(?:import [\w.]+\n)+", "", text, flags=re.M)
    opened = len(re.findall(r"^(?:noncomputable )?section\b|^namespace\b", text, re.M))
    return text + "\nend" * (opened - len(re.findall(r"^end\b", text, re.M))) + "\n"


def comparisons(directory):
    rows = [row for row in inventory.indexed_rows()
            if row["project"] == "project-11" and row["module"] in MODULES]
    sources = {row["module"]: source.decode("utf-8")
               for row, source in inventory.verified_sources(directory, rows)}
    pairs = ",\n    ".join(f"(`{a}, `ClassGroupsAndFieldsReading.{b})" for a, b in PAIRS)
    return "\n".join([
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "set_option maxSynthPendingDepth 3",
        *(close_sections(sources[module]) for module in MODULES),
        CHECK_PAIRS.replace("PAIRS", pairs),
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    code = "import ClassGroupsAndFields\nimport Lean.Util.CollectAxioms\n" + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "ClassGroupsAndFields"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.directory:
        print(f"Replayed {len(MODULES)} project 11 modules and compared {len(PAIRS)} declarations.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
