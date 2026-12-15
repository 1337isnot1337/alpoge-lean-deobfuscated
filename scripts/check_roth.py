"""Build and audit EffectiveRoth, optionally comparing the original project 11 statements."""
import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory

ROOT = Path(__file__).resolve().parents[1]

THEOREMS = [
    "one_le_formNorm",
    "simpleAdmissible_15_3",
    "cubic_example",
    "eval_homogenize",
    "cast_eval_homogenize",
    "homogenize_eq_sum_monomials",
    "coeff_homogenize",
    "formNorm_homogenize",
    "isHomogeneous_homogenize",
    "map_homogenize",
    "binaryPolyEquiv_monomial",
    "squarefree_homogenize",
    "isSquarefreeForm_homogenize",
    "eval_homogenize_ne_zero",
    "one_le_polyNorm_of_irreducible",
    "eval_map_eq_sum",
    "abs_root_le_polyNorm",
    "abs_pow_sub_pow_le",
    "abs_eval_sub_eval_le",
    "abs_eval_homogenize_le",
    "liouville_approximation_bound",
    "log_factor_le",
    "exists_coprime_fraction",
    "rpow_le_of_log_mul_le",
    "rpow_lt_of_log_mul_lt",
    "rothBoundAt_of_coprime_close",
    "coprime_close_of_binaryFormFamily",
    "simpleAdmissible_paramN",
    "roth_family_of_binary_form_family",
    "evalForm_coordChange",
    "isSquarefreeForm_coordChange",
    "formNorm_coordChange_le",
    "isCoprime_shear",
    "formNorm_shear_le",
    "exists_shear_nonvanishing",
    "normalize_coprime_point",
    "log_cutoff_transfer",
    "binary_form_of_positive_inputs",
    "effective_roth_of_binary_form_family",
    "effective_roth_of_positive_input_family",
]

AUDIT = (
    "open EffectiveRothReading\n\n"
    "run_cmd do\n"
    "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]\n"
    "  for decl in ["
    + ", ".join(f"``EffectiveRothReading.{name}" for name in THEOREMS)
    + "] do\n"
    "    let axioms ← Lean.collectAxioms decl\n"
    "    let unexpected := axioms.filter fun ax => !allowed.contains ax\n"
    "    unless unexpected.isEmpty do\n"
    '      throwError "{decl} depends on unexpected axioms {unexpected}"\n'
    '    Lean.logInfo m!"{decl} uses {axioms}"\n'
)

DEFINITION_RFL_CHECKS = """
section
open EffectiveRothReading

-- P.M97282, P.M21204, P.M10391, P.M45653, Statements.EffectiveRoth definitions
example : @w439130.v447140.w206100 = @evalForm := rfl
example : @w439130.v447140.w859874 = @formNorm := rfl
example : @w439130.v447140.v804937 = @polyNorm := rfl
example : @w439130.v447140.w696871 = @maxCoord := rfl
example : @w439130.v447140.w000119 = @IsSquarefreeForm := rfl
example : @w439130.v447140.w123670 = @BinaryFormBound := rfl
example : @w439130.v447140.w433496 = @SimpleAdmissible := rfl
example : @w439130.v447140.w322954 = @BinaryFormFamilyBound := rfl
example : @w439130.v447140.w901609 = @RothBoundAt := rfl
example : @w439130.v447140.w483595 = @QualitativeRoth := rfl
example : @w439130.v447140.w006371 = @RothBoundFamily := rfl
example : @w439130.v447140.w459539 = @PositiveInputBound := rfl
example : @w439130.v447140.w836684 = @shearCutoff := rfl
example : @w439130.v447140.w591814 = @paramN := rfl
example : @w439130.v447140.w149115 = @paramT := rfl
example : @w439130.v447140.w246411 = @rothCutoff := rfl
example : @w439130.v447140.w231272 = @ShearExtension := rfl
example : @w439130.v447140.w829334 = @BinaryToRothReduction := rfl
example : @w403962.w926509.w943374 = @publicRothCutoff := rfl
example : @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @publicRothCutoff := rfl
example : EffectiveRoth.Statement = EffectiveRothStatement := rfl

-- P.M40701 definitions
example : @w403962.w965034.w946152 = @homogenize := rfl
example : @w403962.w965034.w766725 = @binaryPolyEquiv := rfl

-- Top-level reduction produces exact public Statements.EffectiveRoth.Statement
example (C : ℕ → ℕ → ℕ → ℕ) (hC : BinaryFormFamilyBound C)
    (hBound : ∀ d n : ℕ, 2 ≤ d → rothCutoff C d n ≤ publicRothCutoff d n) :
    EffectiveRoth.Statement :=
  effective_roth_of_binary_form_family C hC hBound

-- Specializing w546622 to SimpleAdmissible matches coprime_close_of_binaryFormFamily
example : @w403962.w926509.w546622 w439130.v447140.w433496 =
    @w403962.w926509.w546622 w439130.v447140.w433496 := rfl

end
"""

PAIRS = [
    # Definitions
    ("w439130.v447140.w206100", "EffectiveRothReading.evalForm"),
    ("w439130.v447140.w859874", "EffectiveRothReading.formNorm"),
    ("w439130.v447140.v804937", "EffectiveRothReading.polyNorm"),
    ("w439130.v447140.w696871", "EffectiveRothReading.maxCoord"),
    ("w439130.v447140.w000119", "EffectiveRothReading.IsSquarefreeForm"),
    ("w439130.v447140.w123670", "EffectiveRothReading.BinaryFormBound"),
    ("w439130.v447140.w433496", "EffectiveRothReading.SimpleAdmissible"),
    ("w439130.v447140.w322954", "EffectiveRothReading.BinaryFormFamilyBound"),
    ("w439130.v447140.w901609", "EffectiveRothReading.RothBoundAt"),
    ("w439130.v447140.w483595", "EffectiveRothReading.QualitativeRoth"),
    ("w439130.v447140.w006371", "EffectiveRothReading.RothBoundFamily"),
    ("w439130.v447140.w459539", "EffectiveRothReading.PositiveInputBound"),
    ("w439130.v447140.w836684", "EffectiveRothReading.shearCutoff"),
    ("w439130.v447140.w591814", "EffectiveRothReading.paramN"),
    ("w439130.v447140.w149115", "EffectiveRothReading.paramT"),
    ("w439130.v447140.w246411", "EffectiveRothReading.rothCutoff"),
    ("w439130.v447140.w231272", "EffectiveRothReading.ShearExtension"),
    ("w439130.v447140.w829334", "EffectiveRothReading.BinaryToRothReduction"),
    ("w403962.w926509.w943374", "EffectiveRothReading.publicRothCutoff"),
    ("EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold", "EffectiveRothReading.publicRothCutoff"),
    ("EffectiveRoth.Statement", "EffectiveRothReading.EffectiveRothStatement"),
    ("w403962.w965034.w946152", "EffectiveRothReading.homogenize"),
    ("w403962.w965034.w766725", "EffectiveRothReading.binaryPolyEquiv"),
    # P.M94612 & P.M21204 theorems
    ("w403962.w965034.w981920", "EffectiveRothReading.one_le_formNorm"),
    ("w439130.v447140.w787997", "EffectiveRothReading.simpleAdmissible_15_3"),
    ("w439130.v447140.w449142", "EffectiveRothReading.cubic_example"),
    # P.M40701 theorems
    ("w403962.w965034.w624964", "EffectiveRothReading.eval_homogenize"),
    ("w403962.w965034.w422515", "EffectiveRothReading.cast_eval_homogenize"),
    ("w403962.w965034.w323738", "EffectiveRothReading.homogenize_eq_sum_monomials"),
    ("w403962.w965034.w124793", "EffectiveRothReading.coeff_homogenize"),
    ("w403962.w965034.w909631", "EffectiveRothReading.formNorm_homogenize"),
    ("w403962.w965034.w797842", "EffectiveRothReading.isHomogeneous_homogenize"),
    ("w403962.w965034.w440354", "EffectiveRothReading.map_homogenize"),
    ("w403962.w965034.w422030", "EffectiveRothReading.binaryPolyEquiv_monomial"),
    ("w403962.w965034.w241449", "EffectiveRothReading.squarefree_homogenize"),
    ("w403962.w965034.w069626", "EffectiveRothReading.eval_homogenize_ne_zero"),
    ("w403962.w965034.w729142", "EffectiveRothReading.eval_map_eq_sum"),
    ("w403962.w965034.w529157", "EffectiveRothReading.abs_root_le_polyNorm"),
    ("w403962.w965034.v848100", "EffectiveRothReading.abs_pow_sub_pow_le"),
    ("w403962.w965034.w312723", "EffectiveRothReading.abs_eval_sub_eval_le"),
    # P.M13979 theorems
    ("w403962.w926509.w607951", "EffectiveRothReading.abs_eval_homogenize_le"),
    ("w403962.w926509.w264667", "EffectiveRothReading.liouville_approximation_bound"),
    # P.M16800 theorems
    ("w403962.w926509.w187646", "EffectiveRothReading.log_factor_le"),
    ("w403962.w926509.w046792", "EffectiveRothReading.exists_coprime_fraction"),
    ("w403962.w926509.w616865", "EffectiveRothReading.rpow_le_of_log_mul_le"),
    ("w403962.w926509.w631060", "EffectiveRothReading.rpow_lt_of_log_mul_lt"),
    ("w403962.w926509.w958552", "EffectiveRothReading.rothBoundAt_of_coprime_close"),
    ("w403962.w926509.w015259", "EffectiveRothReading.simpleAdmissible_paramN"),
    ("w403962.w926509.w730895", "EffectiveRothReading.roth_family_of_binary_form_family"),
    # P.M11173 theorems
    ("w403962.w926509.w819138", "EffectiveRothReading.normalize_coprime_point"),
    ("w403962.w926509.w278640", "EffectiveRothReading.log_cutoff_transfer"),
    ("w403962.w926509.w952621", "EffectiveRothReading.binary_form_of_positive_inputs"),
]

CHECK_PAIRS = """
open Lean Meta in
set_option maxHeartbeats 8000000 in
run_meta do
  let names : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in names do
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    let ty := reading.type.instantiateLevelParams reading.levelParams params
    unless ← isDefEq source.type ty do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  -- Also check w546622 specialized at w433496 matches coprime_close_of_binaryFormFamily
  let w546622_ty ← inferType (mkApp (mkConst `w403962.w926509.w546622) (mkConst `w439130.v447140.w433496))
  let coprime_info ← getConstInfo `EffectiveRothReading.coprime_close_of_binaryFormFamily
  unless ← isDefEq w546622_ty coprime_info.type do
    throwError "Different types for w546622 SimpleAdmissible and coprime_close_of_binaryFormFamily"
  logInfo m!"Matched {names.size + 1} declaration types and {definitions} definitions"
"""


@cache
def project_sources(directory):
    """Load project 11 once, with one sequential pass over each of the two archives."""
    rows = (row for row in inventory.indexed_rows() if row["project"] == "project-11")
    return {row["module"]: source for row, source in inventory.verified_sources(directory, rows)}


@cache
def read_source(directory, module):
    try:
        return project_sources(directory)[module].decode("utf-8")
    except KeyError:
        raise SystemExit(f"Unknown module project-11 {module}") from None


def original(directory, module, *ranges):
    """Select inclusive source lines."""
    source = read_source(directory, module)
    if not ranges:
        return source
    lines = source.splitlines(keepends=True)
    return "".join("".join(lines[start - 1:end]) for start, end in ranges)


def strip_imports(text):
    return re.sub(r"^(?:import [\w.]+\n)+", "", text, flags=re.M)


def comparisons(directory):
    """Replay original project-11 Effective Roth declarations and compare with EffectiveRothReading."""
    m97282 = strip_imports(original(directory, "P.M97282")) + "\nend\nend\n"
    m21204 = strip_imports(original(directory, "P.M21204")) + "\nend\nend\n"
    m94612 = strip_imports(original(directory, "P.M94612")) + "\nend\n"
    m05058_bridge = "\n".join([
        "namespace w439130.v447140",
        original(directory, "P.M05058", (57, 57)),
        "end w439130.v447140",
    ])
    m10391_params = "\n".join([
        "namespace w439130.v447140",
        original(directory, "P.M10391", (20, 20), (24, 28), (75, 82), (89, 94)),
        "end w439130.v447140",
    ])
    m40701 = strip_imports(original(directory, "P.M40701")) + "\nend\nend\n"
    m13979 = strip_imports(original(directory, "P.M13979")) + "\nend\nend\n"
    m16800 = strip_imports(original(directory, "P.M16800")) + "\nend\nend\n"
    m69746 = strip_imports(original(directory, "P.M69746")) + "\nend\nend\n"
    m38082 = strip_imports(original(directory, "P.M38082")) + "\nend\nend\n"
    # P.M69746 and P.M11173 both define a file-private helper `w199718` in `w403962.w926509`.
    m11173 = re.sub(
        r"\bw199718\b",
        "w199718_m11173",
        strip_imports(original(directory, "P.M11173")),
    ) + "\nend\nend\n"
    m45653_cutoff = "\n".join([
        original(directory, "P.M45653", (3, 8)),
        "end w403962.w926509",
    ])
    stmt = strip_imports(original(directory, "Statements.EffectiveRoth"))
    pair_literals = ",\n    ".join(f"(`{a}, `{b})" for a, b in PAIRS)
    return "\n".join([
        m97282,
        m21204,
        m94612,
        m05058_bridge,
        m10391_params,
        m40701,
        m13979,
        m16800,
        m69746,
        m38082,
        m11173,
        m45653_cutoff,
        stmt,
        DEFINITION_RFL_CHECKS,
        CHECK_PAIRS.replace("PAIRS", pair_literals),
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    imports = "import EffectiveRoth\nimport Lean.Util.CollectAxioms\n"
    if args.directory:
        imports += "import Mathlib.Computability.Partrec\n"
    code = imports + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "EffectiveRoth"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.directory:
        print("Matched project 11 Effective Roth norms, homogenization, Liouville bound, "
              "exponent accounting, coordinate-change reduction, binary-form-to-Roth reduction, "
              "and public EffectiveRoth statement.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
