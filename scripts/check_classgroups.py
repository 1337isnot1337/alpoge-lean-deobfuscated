"""Build and audit ClassGroupsAndFields, optionally comparing the original project 11 declarations."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

import inventory
from check_abc import checked_pairs

ROOT = Path(__file__).resolve().parents[1]

THEOREMS = [
    "fixedDiscriminant_subset_unramifiedOutside",
    "multiplicity_of_unramifiedOutside",
    "boundedDiscriminant_subset_iUnion",
    "nearlyLinear_of_multiplicity",
    "multiplicity_and_nearlyLinear_of_unramifiedOutside",
    "discr_natAbs_le_pow_of_primes_dvd",
    "cutoff_cast_add_one",
    "cutoff_rpow_pow_eq",
    "unramifiedOutside_of_cutoff",
    "primeFactors_prod_pow_dvd",
    "radicalPow_le_discriminant",
    "le_rpow_one_div_of_pow_le",
    "malleUpper_of_unramifiedOutside",
    "TorsionClasses.mk0_rep",
    "TorsionClasses.rep_pow_isPrincipal",
    "TorsionClasses.rep_pow_eq_span_gen",
    "TorsionClasses.gen_ne_zero",
    "TorsionClasses.gen_hasPowerValuationsAwayFrom",
    "TorsionClasses.eq_of_gen_eq_mul_pow",
    "classGroupTorsion_of_powerClass",
    "PowerClasses.isIntegral_of_pow_eq",
    "PowerClasses.finrank_adjoin_le_of_pow_eq",
    "PowerClasses.finiteDimensional_adjoin_of_pow_eq",
    "PowerClasses.adjoin_gen_eq_top",
    "PowerClasses.numberField_adjoin_of_pow_eq",
    "PowerClasses.finiteDimensional_restrictScalars_adjoin",
    "PowerClasses.discr_adjoinRootField",
    "PowerClasses.adjoinRootField_discr_prime_dvd",
    "PowerClasses.card_adjoinRootField_fiber_le_pow",
    "PowerClasses.finrank_adjoinRootField",
    "PowerClasses.rpow_div_le_self",
    "powerClass_of_unramifiedOutside",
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
    "P.M50657", "P.M58567", "P.M09632", "P.M14822", "P.M64306",
    "P.M99130", "P.M04926", "P.M41150",
    "Statements.ClassGroupsAndFields",
]

STATEMENT = "ClassGroupsAndFields."
SIX = STATEMENT + "ExplicitBounds.CountingFieldsBounds."
FIVE = STATEMENT + "Arithmetic.Variants.ExplicitInequalities.Torsion."

STATEMENT_PAIRS = [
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

-- The anonymous instance at P.M51584:14 has a module-dependent suffix.
-- Identify the unique NumberField instance in each namespace.
open Lean Meta in
run_meta do
  let env ← getEnv
  let instanceName (ns : Name) : MetaM Name := do
    let candidates := env.constants.fold (fun names n _ =>
      if n.getPrefix == ns && n.toString.startsWith (ns.toString ++ ".instNumberField")
      then n :: names else names) []
    let [found] := candidates | throwError "Expected a single NumberField instance in {ns}"
    return found
  let a ← instanceName `w702762
  let b ← instanceName `ClassGroupsAndFieldsReading
  unless ← isDefEq (← getConstInfo a).type (← getConstInfo b).type do
    throwError "Different instance types for {a} and {b}"
  unless ← isDefEq (mkConst a) (mkConst b) do
    throwError "Different instance values for {a} and {b}"
  logInfo "Matched the number field instance"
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
    # P.M26212 re-exports a discriminant predicate and has no declarations.
    modules = [m for m in MODULES if m.startswith("P.")]
    pairs = checked_pairs(sources.__getitem__, "classgroups.tsv", modules)
    pairs.extend(f"(`{a}, `ClassGroupsAndFieldsReading.{b})" for a, b in STATEMENT_PAIRS)
    return "\n".join([
        "set_option autoImplicit false",
        "set_option relaxedAutoImplicit false",
        "set_option maxSynthPendingDepth 3",
        *(close_sections(sources[module]) for module in MODULES),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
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
        print(f"Replayed {len(MODULES)} project 11 modules.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
