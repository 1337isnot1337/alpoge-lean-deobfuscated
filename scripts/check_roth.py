"""Build and audit EffectiveRoth, optionally comparing the original project 11 statements."""
import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory
from check_abc import check_reference, declarations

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
    "ValueBounds.weighted_prime_contradiction",
    "ValueBounds.weighted_form_lower_bound",
    "PointWeights.polynomialBound_valueRelation",
    "PointWeights.polynomialBound_stageFactor",
    "PointWeights.stage_zero_weight_bounds",
    "PointWeights.stage_one_weight_bounds",
    "PrimeContradiction.positive_input_bound",
    "good_reduction_via_resultants",
    "witt_isAdicComplete",
    "exists_witt_root_of_simple_root",
    "squarefree_dehomogenizeBinary",
    "witt_linear_factorization",
    "binary_form_decompositions",
    "admissible_binary_parameters",
    "primrec_natLog2",
    "computable_roth_cutoffs",
    "isWeightedHomogeneous_wittMul",
    "wittMul_coeff_leading",
    "wittVanishingIdeal_eq_wittWeightIdeal",
    "separated_witt_factor_ideal",
    "exists_injective_coordinate_change",
    "exists_common_auxiliary_polynomial",
    "auxiliary_witt_polynomial_at_of_count",
    "auxiliary_witt_polynomial_exists",
    "weighted_witt_coeff_bound",
    "coordinate_transfer_of_coeff_bound",
    "coordinate_transfer",
    "derivative_shift_approximationIdeal",
    "eval_integerWittPoint_coeff_zero",
    "product_lift_nonvanishing",
    "witt_form_linear_factorization",
    "witness_stage_one",
    "witness_stage_two",
    "log_formNorm_nonneg",
    "nonvanishing_witness_of_inputs",
    "eliminationBound",
    "witnessLevel_bounds",
    "binary_form_bound_shift",
    "binary_form_bound_mono",
    "binary_form_family_of_selection_and_witness",
    "qualitativeRoth_of_family",
    "uniformCutoff_le_two_pow",
    "witnessLevel_le_two_pow",
    "rothCutoff_le_publicRothCutoff",
    "rothBoundFamily_public",
    "effective_roth_of_binary_form_family",
    "effective_roth_of_positive_input_family",
    "effective_roth_of_selection_and_witness",
    "witness_family_of_elimination",
    "effective_roth_of_elimination_and_selection",
    "effective_roth_of_elimination_and_uniform_selection",
    "effective_roth_of_uniform_selection",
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

-- P.M36453:89 places the implicit index type earlier in the binder list.
example (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (z : ι → ℤ) :
    w357961.w560388.w846893.w664217 p K z =
      RationalAbcReading.WeightedPoint.integerWittPoint p K z := rfl

-- Compare the recursive filtration before unfolding either recursion.
set_option smartUnfolding false
example : @w439130.null = @RationalAbcReading.WeightedPoint.nullFiltration := rfl
example : @w439130.v285448 =
    @RationalAbcReading.PrimeSelection RationalAbcReading.WeightedPoint.terminalVanishing := rfl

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
example : @w439130.v447140.w283155 = @scaledCutoff := rfl
example : @w439130.v447140.w836684 = @shearCutoff := rfl
example : @w439130.v447140.w591814 = @paramN := rfl
example : @w439130.v447140.w149115 = @paramT := rfl
example : @w439130.v447140.w246411 = @rothCutoff := rfl
example : @w439130.v447140.w886195 = @paramE := rfl
example : @w403962.w926509.w909624 = @elimBound := rfl
example : @w439130.v447140.w356611 = @paramK := rfl
example : @w403962.w926509.w885794 = @paramH := rfl
example : @w403962.w926509.w002529 = @witnessLevel := rfl
example : @w403962.w926509.w716925 = @witnessCutoff := rfl
example : @w439130.v447140.w053542 = @GoodWitnessParams := rfl
example : @w439130.v447140.w053542 = @PointWeights.GoodParams := rfl
example : @w403962.w926509.w055882 = @WitnessConstraints := rfl
example : @w439130.v447140.wt = @ValueBounds.weightVec := rfl
example : @w439130.v447140.w136728 = @ValueBounds.weightedMaxCoord := rfl
example : @w439130.v447140.w417255 = @ValueBounds.weightedSlack := rfl
example : @w439130.v447140.w192940 = @ValueBounds.valueRelation := rfl
example : @w439130.v447140.w041377 = @ValueBounds.encodedPoint := rfl
example : @w439130.v447140.w793855 = @PointWeights.stageFactor := rfl
example : @w439130.v447140.w540466 = @PrimeContradiction.stageExponent := rfl
example : @w439130.v447140.w209927 = @PrimeContradiction.stageWeight := rfl
example : @w439130.v447140.w231272 = @ShearExtension := rfl
example : @w439130.v447140.w829334 = @BinaryToRothReduction := rfl
example : @w403962.w926509.w943374 = @publicRothCutoff := rfl
example : @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @publicRothCutoff := rfl
example : EffectiveRoth.Statement = EffectiveRothStatement := rfl

-- P.M40701 definitions
example : @w403962.w965034.w946152 = @homogenize := rfl
example : @w403962.w965034.w766725 = @binaryPolyEquiv := rfl

-- P.M69746 and P.M38082 public definitions. The three private substitution
-- functions in CoordChange are compared by internal name in the meta check.
example : @w403962.w926509.w505077 = @coordChange := rfl
example : @w403962.w926509.w612610 = @dehomogenize := rfl

-- Top-level reduction produces exact public Statements.EffectiveRoth.Statement
example (C : ℕ → ℕ → ℕ → ℕ) (hC : BinaryFormFamilyBound C)
    (hBound : ∀ d n : ℕ, 2 ≤ d → rothCutoff C d n ≤ publicRothCutoff d n) :
    EffectiveRoth.Statement :=
  effective_roth_of_binary_form_family C hC hBound

-- Weighted forms and binary dehomogenization
example : @w439130.v447140.v475981 = @ValueBounds.WeightedFormLowerBound := rfl
example : @w439130.v447140.w656764 = @ValueBounds.signedCoordFactor := rfl
example : @w439130.v447140.w223495 = @ValueBounds.WeightedNonvanishingAtPrime := rfl
example : @w439130.v447140.w859015 = @ValueBounds.WeightedGoodParams := rfl
example : @w403962.w926509.w738292 = @dehomogenizeBinary := rfl

-- New theorem type comparisons against original project 11 specifications
example : @w439130.v447140.w307991 = @PrimeContradiction.nonvanishingAtPrime := rfl
example : @w439130.v447140.w428036 = @PrimeContradiction.NonvanishingWitness := rfl
example : w439130.v447140.w155979 = PrimeContradiction.PositiveInputFromPrimeSelection := rfl
example : w439130.v447140.w155979 := PrimeContradiction.positive_input_bound
-- The two seven-field structures are distinct inductive types. Transport
-- weighted hypotheses by reconstructing the fields in their original order.
open w439130 w439130.v447140 in
private theorem weightedFormEquiv (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) :
    v999155 a b δ Φ ↔ ValueBounds.IsWeightedSquarefreeForm a b δ Φ := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;> exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

open w439130.v447140 in
private theorem weightedWitnessEquiv (a b δ k K : ℕ) (e μ : ℝ) :
    w054939 a b δ k K e μ ↔ ValueBounds.WeightedNonvanishingWitness a b δ k K e μ :=
  ⟨fun h Φ hΦ => h Φ ((weightedFormEquiv _ _ _ _).mpr hΦ),
   fun h Φ hΦ => h Φ ((weightedFormEquiv _ _ _ _).mp hΦ)⟩

-- P.M79108, lines 227–238. Check the readable contradiction at the
-- archived type, including the witness and the one-stage selection rule.
open w439130 w439130.v447140 MvPolynomial in
WEIGHTED_HEADER
  exact ValueBounds.weighted_prime_contradiction ha hab w619423 w424746 w284538 hμ hβ w959597
    w328243 ((weightedWitnessEquiv _ _ _ _ _ _ _).mp hN) hC ((weightedFormEquiv _ _ _ _).mp hΦ)
    hx hy hm w831488 w632629 hQ w898405 i hai hib w573381 w290392

private theorem weightedBoundEquiv :
    w439130.v447140.w829290 ↔ ValueBounds.WeightedFormBoundFromWitness := by
  constructor
  · intro h a b δ n k K J₀ Q e μ ha hab hδ hG hN hC Φ hΦ
    exact h a b δ n k K J₀ Q e μ ha hab hδ hG
      ((weightedWitnessEquiv _ _ _ _ _ _ _).mpr hN) hC Φ ((weightedFormEquiv _ _ _ _).mpr hΦ)
  · intro h a b δ n k K J₀ Q e μ ha hab hδ hG hN hC Φ hΦ
    exact h a b δ n k K J₀ Q e μ ha hab hδ hG
      ((weightedWitnessEquiv _ _ _ _ _ _ _).mp hN) hC Φ ((weightedFormEquiv _ _ _ _).mp hΦ)

example : w439130.v447140.w829290 := weightedBoundEquiv.mpr ValueBounds.weighted_form_lower_bound

-- Compare the additional derivative in P.M75506:83 at arbitrary inputs.
-- P.M36453 and the reading declare the implicit index type in different orders.
example {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    (I : w357961.w560388.w846893.v174850 dep) (Q : w357961.w560388.w846893.v129527 K dep) :
    w357961.w560388.w846893.D p K I Q = RationalAbcReading.Auxiliary.wittDerivative p K I Q := rfl

-- Both witness modules implement the predicate in P.M10391, lines 55–62.
example : @w439130.v447140.w428036 = @NonvanishingWitness := rfl
example : @w403962.w926509.w545600 = @linearWittForm := rfl
example : @w403962.w926509.w419294 = @wittEvalForm := rfl
example : @w403962.w926509.w295227 = @approximationIdeal := rfl
example : @w403962.w926509.w124469 = @embedTwoToThree := rfl
example : @w403962.w926509.w597723 = @valueRelationWitt := rfl
example : w403962.w926509.w370235 = GoodReductionProp := rfl
example : w403962.w926509.w376483 = WittFactorizationProp := rfl
example : @w403962.w926509.w154830 = @AuxiliaryWittPolynomialAt := rfl
example : w403962.w926509.w964252 = AuxiliaryWittPolynomialExists := rfl
example : w403962.w926509.w466948 = SeparatedFactorsProp := rfl
example : w403962.w926509.w159281 = DerivativeShiftProp := rfl
example : w403962.w926509.w029926 = EliminationBoundProp := rfl
example : w403962.w926509.w633102 = BinaryFormDecompProp := rfl
example : w403962.w926509.w799280 = CoordinateTransferProp := rfl
example : w403962.w926509.w523552 = ProductNonvanishingProp := rfl
example : w403962.w926509.w193466 = NonvanishingWitnessOfInputs := rfl
example : @w403962.w926509.w799813 = @WitnessParamsExist := rfl
example : w403962.w926509.w370235 := good_reduction_via_resultants
example : w403962.w926509.w376483 := witt_form_linear_factorization
example : w403962.w926509.w964252 := auxiliary_witt_polynomial_exists
example : w403962.w926509.w466948 := separated_witt_factor_ideal
example : w403962.w926509.w159281 := derivative_shift_approximationIdeal
example (hElim : RationalAbcReading.Certificates.Elimination) : w403962.w926509.w029926 :=
  eliminationBound hElim
example : w403962.w926509.w633102 := binary_form_decompositions
example : w403962.w926509.w799280 := coordinate_transfer
example : w403962.w926509.w523552 := product_lift_nonvanishing
example : w403962.w926509.w956053 := admissible_binary_parameters
example : w403962.w926509.w193466 := nonvanishing_witness_of_inputs
example : w403962.w926509.w548495 := computable_roth_cutoffs
example (hElim : RationalAbcReading.Certificates.Elimination) :
    w403962.w926509.w799813 w403962.w926509.w002529 w439130.v447140.w433496 :=
  witness_family_of_elimination hElim
example (hElim : RationalAbcReading.Certificates.Elimination)
    (hSel : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      RationalAbcReading.PrimeSelection RationalAbcReading.WeightedPoint.terminalVanishing
        (Fin 3) Unit (Fin 2) n 2 (witnessLevel n d t)
        (RationalAbcReading.heightEnvelope RationalAbcReading.explicitGrowth 3 2 n (witnessLevel n d t))
        (RationalAbcReading.heightEnvelope RationalAbcReading.explicitGrowth 3 2 n (witnessLevel n d t))) :
    EffectiveRoth.Statement :=
  effective_roth_of_elimination_and_selection hElim hSel

example (hElim : RationalAbcReading.Certificates.Elimination)
    (uniform : RationalAbcReading.UniformFiniteBound
      (RationalAbcReading.PrimeSelection RationalAbcReading.WeightedPoint.terminalVanishing)
      (RationalAbcReading.heightEnvelope RationalAbcReading.explicitGrowth)) :
    EffectiveRoth.Statement :=
  effective_roth_of_elimination_and_uniform_selection hElim uniform

example (uniform : RationalAbcReading.UniformFiniteBound
      (RationalAbcReading.PrimeSelection RationalAbcReading.WeightedPoint.terminalVanishing)
      (RationalAbcReading.heightEnvelope RationalAbcReading.explicitGrowth)) :
    EffectiveRoth.Statement :=
  effective_roth_of_uniform_selection uniform

-- The intermediate reduction accepts a general selector, a witness family
-- (P.M74725, lines 17–20), and a scaled and sheared cutoff bound.
open w439130 w439130.v447140 w403962.w926509 in
example (k : ℕ → ℕ → ℕ → ℕ) (J₀ Q : ℕ → ℕ → ℕ)
    (hSel : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      v285448 (Fin 3) Unit (Fin 2) n 2 (k n d t) (J₀ n (k n d t)) (Q n (k n d t)))
    (hWit : w799813 k w433496)
    (hBound : ∀ d n : ℕ, 2 ≤ d →
      w246411 (fun m e t => w836684 (w283155 (J₀ m (k m e t)) (Q m (k m e t)) (k m e t)) e)
        d n ≤ w943374 d n) :
    EffectiveRoth.Statement :=
  effective_roth_of_selection_and_witness k J₀ Q hSel hWit hBound

end
"""

PAIRS = [
    # Original shared coordinates and filtration used by the witness statements
    ("w357961.w560388.w846893.v973332", "RationalAbcReading.WeightedCount.Support.WittCoordIdx"),
    ("w357961.w560388.w846893.w048810", "RationalAbcReading.WeightedCount.Support.finite_wittCoordIdx"),
    ("w357961.w560388.w846893.v129527", "RationalAbcReading.WeightedCount.Support.WittCoordinatePolynomial"),
    ("w357961.w560388.w846893.v174850", "RationalAbcReading.WeightedCount.Support.WittMultiIndex"),
    ("w357961.w560388.w846893.w300491", "RationalAbcReading.WeightedCount.Support.WittFamily"),
    ("w357961.w560388.w846893.w269440", "RationalAbcReading.WeightedCount.Support.coordWeight"),
    ("w357961.w560388.w846893.v957260", "RationalAbcReading.WeightedCount.Support.indexWeight"),
    ("w357961.w560388.w846893.w271546", "RationalAbcReading.Auxiliary.weightAtMost"),
    ("w357961.w560388.w846893.w360719", "RationalAbcReading.WeightedCount.Support.weightAtLeast"),
    ("w357961.w560388.w846893.ev", "RationalAbcReading.WeightedCount.Support.evalWitt"),
    ("w357961.w560388.w846893.w317477", "RationalAbcReading.WeightedCount.Support.wittVariables"),
    ("w357961.w560388.w846893.w199037", "RationalAbcReading.Certificates.liftForm"),
    ("w357961.w080701.w702044", "RationalAbcReading.Certificates.PrimeFieldClosure"),
    ("w439130.v023688", "RationalAbcReading.integerLogHeight"),
    ("w439130.w783971", "RationalAbcReading.WeightedPoint.relationSpace"),
    ("w439130.null", "RationalAbcReading.WeightedPoint.nullFiltration"),
    ("w439130.v665907", "RationalAbcReading.PolynomialBound"),
    ("w357961.w560388.w846893.w548977", "RationalAbcReading.WeightedCount.Support.exactWeight"),
    ("w357961.w560388.w846893.w652669", "RationalAbcReading.Certificates.derivativeIdeal"),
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
    # P.M69746 definitions and theorems
    ("w403962.w926509.w505077", "EffectiveRothReading.coordChange"),
    ("w403962.w926509.w569179", "EffectiveRothReading.substImages"),
    ("w403962.w926509.w201382", "EffectiveRothReading.substImagesRat"),
    ("w403962.w926509.w379542", "EffectiveRothReading.adjugateImagesRat"),
    ("w403962.w926509.w195305", "EffectiveRothReading.coordChange_eq_aeval"),
    ("w403962.w926509.w741659", "EffectiveRothReading.eval_aeval_eq"),
    ("w403962.w926509.w316350", "EffectiveRothReading.evalForm_coordChange"),
    ("w403962.w926509.w979820", "EffectiveRothReading.squarefree_of_inverse_ringHom"),
    ("w403962.w926509.w611548", "EffectiveRothReading.map_rat_coordChange"),
    ("w403962.w926509.w419824", "EffectiveRothReading.isSquarefreeForm_coordChange"),
    ("w403962.w926509.w199718", "EffectiveRothReading.formNorm_nonneg"),
    ("w403962.w926509.w095030", "EffectiveRothReading.formNorm_eq_sum_of_subset"),
    ("w403962.w926509.w472870", "EffectiveRothReading.formNorm_add_le"),
    ("w403962.w926509.w154911", "EffectiveRothReading.formNorm_sum_le"),
    ("w403962.w926509.w673925", "EffectiveRothReading.formNorm_monomial_le"),
    ("w403962.w926509.w578213", "EffectiveRothReading.formNorm_mul_le"),
    ("w403962.w926509.w232079", "EffectiveRothReading.formNorm_one_le"),
    ("w403962.w926509.w862348", "EffectiveRothReading.formNorm_pow_le"),
    ("w403962.w926509.w598757", "EffectiveRothReading.formNorm_prod_le"),
    ("w403962.w926509.w418231", "EffectiveRothReading.formNorm_C_mul_le"),
    ("w403962.w926509.w102030", "EffectiveRothReading.formNorm_linear_le"),
    ("w403962.w926509.w292945", "EffectiveRothReading.formNorm_coordChange_le"),
    # P.M38082 definition and theorems
    ("w403962.w926509.w612610", "EffectiveRothReading.dehomogenize"),
    ("w403962.w926509.w665223", "EffectiveRothReading.dehomogenize_eval"),
    ("w403962.w926509.w734854", "EffectiveRothReading.homogeneous_support_sum"),
    ("w403962.w926509.w172585", "EffectiveRothReading.dehomogenize_natDegree_le"),
    ("w403962.w926509.w261434", "EffectiveRothReading.dehomogenize_coeff"),
    ("w403962.w926509.w335041", "EffectiveRothReading.dehomogenize_ne_zero"),
    ("w403962.w926509.w043097", "EffectiveRothReading.exists_shear_nonvanishing"),
    # P.M11173 helpers (the second w199718 is renamed during replay)
    ("w403962.w926509.w737927", "EffectiveRothReading.ne_zero_of_isSquarefreeForm"),
    ("w403962.w926509.w199718_m11173", "EffectiveRothReading.formNorm_nonneg"),
    ("w403962.w926509.w503708", "EffectiveRothReading.one_le_formNorm"),
    ("w403962.w926509.w929465", "EffectiveRothReading.exists_sign_mul_abs"),
    # P.M11173 theorems
    ("w403962.w926509.w819138", "EffectiveRothReading.normalize_coprime_point"),
    ("w403962.w926509.w278640", "EffectiveRothReading.log_cutoff_transfer"),
    ("w403962.w926509.w952621", "EffectiveRothReading.binary_form_of_positive_inputs"),
    # New definitions (P.M10391, P.M74725, P.M75506, P.M05058)
    ("w439130.v447140.w283155", "EffectiveRothReading.scaledCutoff"),
    ("w439130.v447140.w886195", "EffectiveRothReading.paramE"),
    ("w403962.w926509.w909624", "EffectiveRothReading.elimBound"),
    ("w439130.v447140.w356611", "EffectiveRothReading.paramK"),
    ("w403962.w926509.w885794", "EffectiveRothReading.paramH"),
    ("w403962.w926509.w002529", "EffectiveRothReading.witnessLevel"),
    ("w403962.w926509.w716925", "EffectiveRothReading.witnessCutoff"),
    ("w439130.v447140.w053542", "EffectiveRothReading.GoodWitnessParams"),
    ("w403962.w926509.w055882", "EffectiveRothReading.WitnessConstraints"),
    ("w439130.v447140.wt", "EffectiveRothReading.ValueBounds.weightVec"),
    ("w439130.v447140.w136728", "EffectiveRothReading.ValueBounds.weightedMaxCoord"),
    ("w439130.v447140.w417255", "EffectiveRothReading.ValueBounds.weightedSlack"),
    ("w439130.v447140.w192940", "EffectiveRothReading.ValueBounds.valueRelation"),
    ("w439130.v447140.w041377", "EffectiveRothReading.ValueBounds.encodedPoint"),
    ("w439130.v447140.w793855", "EffectiveRothReading.PointWeights.stageFactor"),
    ("w439130.v447140.w540466", "EffectiveRothReading.PrimeContradiction.stageExponent"),
    ("w439130.v447140.w209927", "EffectiveRothReading.PrimeContradiction.stageWeight"),
    # Weighted form and prime-selection definitions
    ("w439130.v447140.v475981", "EffectiveRothReading.ValueBounds.WeightedFormLowerBound"),
    ("w439130.v447140.w656764", "EffectiveRothReading.ValueBounds.signedCoordFactor"),
    ("w439130.v447140.w223495", "EffectiveRothReading.ValueBounds.WeightedNonvanishingAtPrime"),
    ("w439130.v447140.w859015", "EffectiveRothReading.ValueBounds.WeightedGoodParams"),
    ("w439130.v447140.w053542", "EffectiveRothReading.PointWeights.GoodParams"),
    ("w439130.v447140.w307991", "EffectiveRothReading.PrimeContradiction.nonvanishingAtPrime"),
    ("w439130.v447140.w428036", "EffectiveRothReading.PrimeContradiction.NonvanishingWitness"),
    ("w439130.v447140.w155979", "EffectiveRothReading.PrimeContradiction.PositiveInputFromPrimeSelection"),
    # P.M71398 stage-weight inequalities
    ("w403962.w926509.w957920", "EffectiveRothReading.PointWeights.stage_zero_weight_bounds"),
    ("w403962.w926509.w502415", "EffectiveRothReading.PointWeights.stage_one_weight_bounds"),
    # P.M19983 and P.M45235 computability helpers
    ("w439130.w947723", "EffectiveRothReading.computable_add"),
    ("w439130.w040872", "EffectiveRothReading.computable_mul"),
    ("w439130.v100079", "EffectiveRothReading.computable_pow"),
    ("w439130.w004186", "EffectiveRothReading.computable_const"),
    ("w403962.w926509.w216461", "EffectiveRothReading.natLog2_succ"),
    ("w403962.w926509.w149688", "EffectiveRothReading.computable_sub"),
    ("w403962.w926509.w519757", "EffectiveRothReading.computable_witnessLevel"),
    ("w403962.w926509.w693146", "EffectiveRothReading.computable_witnessCutoff"),
    # P.M95651 Witt-vector completeness and Hensel lifting
    ("w403962.w926509.w665081.w843543", "EffectiveRothReading.mul_p_pow_coeffs"),
    ("w403962.w926509.w665081.w383297", "EffectiveRothReading.p_pow_dvd_iff_coeff_zero"),
    ("w403962.w926509.w665081.w835477", "EffectiveRothReading.mem_p_pow_smul_top_iff_coeff_zero"),
    ("w403962.w926509.w665081.w763967", "EffectiveRothReading.truncate_eq_iff_coeff_eq"),
    ("w403962.w926509.w665081.w506843", "EffectiveRothReading.sub_coeff_zero_iff_coeff_eq"),
    ("w403962.w926509.w665081.w271837", "EffectiveRothReading.smodEq_p_pow_iff_coeff_eq"),
    ("w403962.w926509.w665081.v628151", "EffectiveRothReading.witt_isAdicComplete"),
    ("w403962.w926509.w665081.w673075", "EffectiveRothReading.exists_witt_root_of_simple_root"),
    # P.M29167 binary dehomogenization
    ("w403962.w926509.w738292", "EffectiveRothReading.dehomogenizeBinary"),
    ("w403962.w926509.w251517", "EffectiveRothReading.homogenize_dehomogenizeBinary"),
    ("w403962.w926509.w354489", "EffectiveRothReading.support_exponents_sum_eq_degree"),
    ("w403962.w926509.w057426", "EffectiveRothReading.dehomogenizeBinary_coeff_sum"),
    ("w403962.w926509.w662543", "EffectiveRothReading.dehomogenizeBinary_coeff"),
    ("w403962.w926509.w051364", "EffectiveRothReading.dehomogenizeBinary_natDegree_le"),
    ("w403962.w926509.w263773", "EffectiveRothReading.eq_of_dehomogenizeBinary_eq"),
    ("w403962.w926509.w428813", "EffectiveRothReading.eval_one_zero_eq_coeff"),
    ("w403962.w926509.w028091", "EffectiveRothReading.dehomogenizeBinary_map"),
    ("w403962.w926509.w175216", "EffectiveRothReading.squarefree_dehomogenizeBinary"),
    # P.M45235 & P.M42982 theorems
    ("w403962.w926509.w553206", "EffectiveRothReading.primrec_natLog2"),
    ("w403962.w926509.w741881", "EffectiveRothReading.computable_roth_cutoffs"),
    ("w403962.w926509.w491325", "EffectiveRothReading.witt_linear_factorization"),
    # P.M79108 · ValueBounds
    # The last two statements require the separate weighted-form equivalence below.
    ("w403962.w965034.Liouville.w469918", "EffectiveRothReading.ValueBounds.integerLogHeight_mul_le"),
    ("w403962.w965034.Liouville.w269138", "EffectiveRothReading.ValueBounds.integerLogHeight_eq_log_abs"),
    ("w403962.w965034.Liouville.w805544", "EffectiveRothReading.ValueBounds.integerLogHeight_eq_zero_of_abs_le_one"),
    ("w403962.w965034.Liouville.w406082", "EffectiveRothReading.ValueBounds.integerLogHeight_le_log"),
    ("w403962.w965034.Liouville.w322328", "EffectiveRothReading.ValueBounds.integerLogHeight_le_mul_log"),
    ("w403962.w965034.Liouville.w450468", "EffectiveRothReading.ValueBounds.formNorm_nonneg"),
    ("w403962.w965034.Liouville.w180868", "EffectiveRothReading.ValueBounds.abs_coeff_le_formNorm"),
    ("w403962.w965034.Liouville.w695118", "EffectiveRothReading.ValueBounds.abs_coeff_rename_le_formNorm"),
    ("w403962.w965034.Liouville.w861022", "EffectiveRothReading.ValueBounds.coeff_rename_single_two_eq_zero"),
    ("w403962.w965034.Liouville.w131919", "EffectiveRothReading.ValueBounds.abs_coeff_valueRelation_le_formNorm"),
    ("w403962.w965034.Liouville.w611992", "EffectiveRothReading.ValueBounds.weightedDegree_eq_of_coeff_ne_zero"),
    ("w403962.w965034.Liouville.w787516", "EffectiveRothReading.ValueBounds.totalDegree_le_of_isWeightedHomogeneous"),
    ("w403962.w965034.Liouville.w065011", "EffectiveRothReading.ValueBounds.totalDegree_valueRelation_le"),
    ("w403962.w965034.Liouville.w664334", "EffectiveRothReading.ValueBounds.pow_dvd_evalForm_zero_left"),
    ("w403962.w965034.Liouville.w550688", "EffectiveRothReading.ValueBounds.pow_dvd_evalForm_zero_right"),
    ("w403962.w965034.Liouville.w165400", "EffectiveRothReading.ValueBounds.weightedMaxCoord_nonneg"),
    ("w403962.w965034.Liouville.w231487", "EffectiveRothReading.ValueBounds.abs_fst_le_weightedMaxCoord_pow"),
    ("w403962.w965034.Liouville.w350084", "EffectiveRothReading.ValueBounds.abs_snd_le_weightedMaxCoord_pow"),
    ("w403962.w965034.Liouville.w584942", "EffectiveRothReading.ValueBounds.weightedMaxCoord_pow_le_abs_evalForm_zero_left"),
    ("w403962.w965034.Liouville.w687377", "EffectiveRothReading.ValueBounds.weightedMaxCoord_pow_le_abs_evalForm_zero_right"),
    # P.M02479 · PointWeights
    ("w403962.w926509.w634796", "EffectiveRothReading.PointWeights.polynomialBound_valueRelation"),
    ("w403962.w926509.w828195", "EffectiveRothReading.PointWeights.eval_encodedPoint_valueRelation"),
    ("w403962.w926509.w369099", "EffectiveRothReading.PointWeights.polynomialBound_stageFactor"),
    ("w403962.w926509.w330974", "EffectiveRothReading.PointWeights.eval_encodedPoint_stageFactor_zero"),
    ("w403962.w926509.w325914", "EffectiveRothReading.PointWeights.eval_encodedPoint_stageFactor_succ"),
    # P.M07083 · PrimeContradiction
    ("w403962.w926509.w294477", "EffectiveRothReading.PrimeContradiction.positive_input_bound"),
    # P.M30137 · Resultant
    ("w403962.w926509.w000119.w714259", "EffectiveRothReading.cons_apply_one"),
    ("w403962.w926509.w000119.w866188", "EffectiveRothReading.weight_one_fin_two"),
    ("w403962.w926509.w000119.w101148", "EffectiveRothReading.weight_one_cons"),
    ("w403962.w926509.w000119.w720023", "EffectiveRothReading.int_weight_one_fin_one"),
    ("w403962.w926509.w000119.w538390", "EffectiveRothReading.finSuccEquiv_coeff_weightedHomogeneous"),
    ("w403962.w926509.w000119.w566172", "EffectiveRothReading.finSuccEquiv_coeff_eq_zero_of_lt"),
    ("w403962.w926509.w000119.w089804", "EffectiveRothReading.finSuccEquiv_top_coeff"),
    ("w403962.w926509.w000119.w174107", "EffectiveRothReading.evalForm_one_zero_eq_top_coeff"),
    ("w403962.w926509.w000119.w495099", "EffectiveRothReading.exists_unique_coeff_eval_one"),
    ("w403962.w926509.w000119.w024851", "EffectiveRothReading.derivative_coeff_weightedHomogeneous"),
    ("w403962.w926509.w000119.w671108", "EffectiveRothReading.sylvester_entry_weightedHomogeneous"),
    ("w403962.w926509.w000119.w998783", "EffectiveRothReading.det_weightedHomogeneous_of_entries"),
    ("w403962.w926509.w000119.w338210", "EffectiveRothReading.natDegree_derivative_eq_sub_one"),
    ("w403962.w926509.w000119.w129140", "EffectiveRothReading.natDegree_le_of_mul_eq_no_common_prime"),
    ("w403962.w926509.w000119.w211741", "EffectiveRothReading.not_prime_dvd_derivative_of_squarefree"),
    ("w403962.w926509.w000119.w741894", "EffectiveRothReading.resultant_ne_zero_of_no_common_prime"),
    # P.M85093 · GoodReduction
    ("w403962.w926509.w000119.w224677", "EffectiveRothReading.finSuccEquiv_map"),
    ("w403962.w926509.w000119.w068419", "EffectiveRothReading.squarefree_ringEquiv"),
    ("w403962.w926509.w000119.v472125", "EffectiveRothReading.resultant_derivative_ne_zero_of_squarefree"),
    ("w403962.w926509.w000119.w829185", "EffectiveRothReading.intCast_ne_zero_of_not_dvd"),
    ("w403962.w926509.w000119.w599089", "EffectiveRothReading.squarefree_map_of_resultant_ne_zero"),
    ("w403962.w926509.w000119.w685292", "EffectiveRothReading.resultant_eq_det_sylvester"),
    ("w403962.w926509.w000119.w885956", "EffectiveRothReading.resultant_eval_one_eq_single_coeff"),
    ("w403962.w926509.w000119.w180868", "EffectiveRothReading.abs_coeff_le_formNorm"),
    ("w403962.w926509.w000119.w810856", "EffectiveRothReading.abs_sylvester_entry_le"),
    ("w403962.w926509.w000119.w844373", "EffectiveRothReading.abs_resultant_le"),
    ("w403962.w926509.w000119.w155355", "EffectiveRothReading.log_mul_le_of_factorial_bound"),
    ("w403962.w926509.w000119.w058253", "EffectiveRothReading.integerLogHeight_discriminant_le"),
    ("w403962.w926509.w000119.w537036", "EffectiveRothReading.squarefree_mod_p_of_not_dvd"),
    ("w403962.w926509.w614909", "EffectiveRothReading.good_reduction_via_resultants"),
    # P.M74519 · BinaryForms
    ("w403962.w926509.w416331", "EffectiveRothReading.monomial_eq_C_mul_X_pow"),
    ("w403962.w926509.w697161", "EffectiveRothReading.support_exponents_sum"),
    ("w403962.w926509.w666430", "EffectiveRothReading.finsupp_fin2_ext"),
    ("w403962.w926509.w122797", "EffectiveRothReading.totalDegree_X_pow_mul_X_pow_le"),
    ("w403962.w926509.w098619", "EffectiveRothReading.exists_min_support_coord"),
    ("w403962.w926509.w210852", "EffectiveRothReading.BinaryElimRepr"),
    ("w403962.w926509.w210852.v665726", "EffectiveRothReading.BinaryElimRepr.zero"),
    ("w403962.w926509.w210852.add", "EffectiveRothReading.BinaryElimRepr.add"),
    ("w403962.w926509.w210852.v338785", "EffectiveRothReading.BinaryElimRepr.C_mul"),
    ("w403962.w926509.w433093", "EffectiveRothReading.monomial_pow_binaryElimRepr"),
    ("w403962.w926509.w813999", "EffectiveRothReading.binary_form_decompositions"),
    # P.M33124 · WitnessParameters
    ("w403962.w926509.w318135", "EffectiveRothReading.admissible_kappa_sq_bound"),
    ("w403962.w926509.w718748", "EffectiveRothReading.binary_parameter_strict_ineq"),
    ("w403962.w926509.w337580", "EffectiveRothReading.admissible_binary_parameters"),
    # P.M75506 & P.M74725 witness specifications
    ("w403962.w926509.w545600", "EffectiveRothReading.linearWittForm"),
    ("w403962.w926509.w419294", "EffectiveRothReading.wittEvalForm"),
    ("w403962.w926509.w295227", "EffectiveRothReading.approximationIdeal"),
    ("w403962.w926509.w124469", "EffectiveRothReading.embedTwoToThree"),
    ("w403962.w926509.w597723", "EffectiveRothReading.valueRelationWitt"),
    ("w403962.w926509.w370235", "EffectiveRothReading.GoodReductionProp"),
    ("w403962.w926509.w376483", "EffectiveRothReading.WittFactorizationProp"),
    ("w403962.w926509.w154830", "EffectiveRothReading.AuxiliaryWittPolynomialAt"),
    ("w403962.w926509.w964252", "EffectiveRothReading.AuxiliaryWittPolynomialExists"),
    ("w403962.w926509.w466948", "EffectiveRothReading.SeparatedFactorsProp"),
    ("w403962.w926509.w159281", "EffectiveRothReading.DerivativeShiftProp"),
    ("w403962.w926509.w029926", "EffectiveRothReading.EliminationBoundProp"),
    ("w403962.w926509.w633102", "EffectiveRothReading.BinaryFormDecompProp"),
    ("w403962.w926509.w799280", "EffectiveRothReading.CoordinateTransferProp"),
    ("w403962.w926509.w523552", "EffectiveRothReading.ProductNonvanishingProp"),
    ("w403962.w926509.w193466", "EffectiveRothReading.NonvanishingWitnessOfInputs"),
    ("w403962.w926509.w799813", "EffectiveRothReading.WitnessParamsExist"),
    ("w439130.v447140.w428036", "EffectiveRothReading.NonvanishingWitness"),
]

CHECK_PAIRS = """
open Lean Meta in
set_option smartUnfolding false in
set_option maxHeartbeats 8000000 in
run_meta do
  let names : Array (Name × Name) := #[PAIRS]
  let env ← getEnv
  -- The archived files are replayed in the current module. Imported private
  -- helpers belong to their own modules. Reject missing or ambiguous names.
  let resolveDecl (n : Name) (modules : List Name) : MetaM Name := do
    let candidates := n :: modules.map (fun m => mkPrivateNameCore m n)
    match candidates.filter (fun c => env.contains c) with
    | [c] => return c
    | [] => throwError "Missing declaration {n}"
    | _ => throwError "Ambiguous declaration {n}"
  let mut definitions : Nat := 0
  for (a, b) in names do
    let a ← resolveDecl a [env.mainModule]
    let b ← resolveDecl b [`EffectiveRoth.CoordChange, `EffectiveRoth.PositiveReduction,
      `EffectiveRoth.Computability, `EffectiveRoth.BinaryForms, `EffectiveRoth.WitnessParameters,
      `EffectiveRoth.Resultant, `EffectiveRoth.GoodReduction]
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


def comparisons(directory, pairs=PAIRS):
    """Replay original project-11 Effective Roth declarations and compare with EffectiveRothReading."""
    # Replay the actual Witt coordinates, lift, log height, filtration and
    # prime-selection predicate in their original namespaces.
    witt_sources = "\n".join([
        "noncomputable section",
        original(directory, "P.M36453", (8, 36), (40, 43), (45, 45), (47, 47), (55, 78),
                 (88, 89), (93, 93), (106, 106)),
        original(directory, "P.M28689", (8, 14), (66, 66)),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101), (121, 121)),
        "end",
    ])
    m97282 = strip_imports(original(directory, "P.M97282")) + "\nend\nend\n"
    m21204 = strip_imports(original(directory, "P.M21204")) + "\nend\nend\n"
    m94612 = strip_imports(original(directory, "P.M94612")) + "\nend\n"
    m05058_bridge = "\n".join([
        "noncomputable section",
        "namespace w439130.v447140",
        "open w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M05058", (23, 45), (51, 57)),
        "end w439130.v447140",
        "end",
    ])
    m10391_params = "\n".join([
        "noncomputable section",
        "namespace w439130.v447140",
        "open w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M10391", (8, 28), (36, 94)),
        "end w439130.v447140",
        "end",
    ])
    m74725 = strip_imports(original(directory, "P.M74725")) + "\nend\n"
    m75506_specs = "\n".join([
        "noncomputable section",
        "namespace w403962.w926509",
        "open w439130 w439130.v447140",
        "open w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M75506", (11, 168)),
        "end w403962.w926509",
        "end",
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
    m71398 = strip_imports(original(directory, "P.M71398")) + "\nend\nend\n"
    m79108 = strip_imports(original(directory, "P.M79108")) + "\nend\nend\n"
    m02479 = strip_imports(original(directory, "P.M02479")) + "\nend\nend\n"
    # Skip unused opens of Mathlib's Liouville namespace and P.M23309's
    # v896959. P.M07083 refers to its source helpers as w965034.Liouville.*.
    m07083 = "\n".join([
        original(directory, "P.M07083", (5, 8)),
        "open w439130 w439130.v447140 w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M07083", (11, 249)),
        "end\nend",
    ])
    m19983 = original(directory, "P.M19983", (3, 6), (9, 21)) + "\nend\nend\n"
    m30137 = strip_imports(original(directory, "P.M30137")) + "\nend\nend\n"
    m85093 = strip_imports(original(directory, "P.M85093"))
    m74519 = strip_imports(original(directory, "P.M74519")) + "\nend\n"
    m33124 = strip_imports(original(directory, "P.M33124")) + "\nend\nend\n"
    m45235 = strip_imports(original(directory, "P.M45235")) + "\nend\nend\n"
    m95651 = strip_imports(original(directory, "P.M95651")) + "\nend\n"
    m29167 = strip_imports(original(directory, "P.M29167")) + "\nend\nend\n"
    m42982 = strip_imports(original(directory, "P.M42982")) + "\nend\nend\n"
    m45653_cutoff = "\n".join([
        original(directory, "P.M45653", (3, 8)),
        "end w403962.w926509",
    ])
    stmt = strip_imports(original(directory, "Statements.EffectiveRoth"))
    pair_literals = ",\n    ".join(f"(`{a}, `{b})" for a, b in pairs)
    return "\n".join([
        witt_sources,
        m97282,
        m21204,
        m94612,
        m05058_bridge,
        m10391_params,
        m74725,
        m75506_specs,
        m40701,
        m13979,
        m16800,
        m69746,
        m38082,
        m11173,
        m71398,
        m79108,
        m02479,
        m07083,
        m30137,
        m85093,
        m74519,
        m33124,
        m19983,
        m45235,
        m95651,
        m29167,
        m42982,
        m45653_cutoff,
        stmt,
        DEFINITION_RFL_CHECKS.replace(
            "WEIGHTED_HEADER",
            original(directory, "P.M79108", (227, 238)).replace("theorem w517891", "example").rstrip(),
        ),
        CHECK_PAIRS.replace("PAIRS", pair_literals),
    ])


WHOLE_MODULES = {
    "P.M10391", "P.M40701", "P.M75506",
    "P.M02479", "P.M07083", "P.M11173", "P.M13979", "P.M16800", "P.M19983", "P.M21204",
    "P.M29167", "P.M30137", "P.M33124", "P.M38082", "P.M42982", "P.M45235", "P.M69746",
    "P.M71398", "P.M74519", "P.M74725", "P.M79108", "P.M85093", "P.M94612", "P.M95651",
}

# Two theorem types contain the independently declared seven-field record.
# Compare the entire types, using the existing proofs in both directions.
TRANSPORT = {
    ("w403962.w965034.Liouville.w517891", "EffectiveRothReading.ValueBounds.weighted_prime_contradiction"):
        "by\n  simp only [weightedFormEquiv, weightedWitnessEquiv] <;> rfl",
    ("w403962.w965034.w955009", "EffectiveRothReading.ValueBounds.weighted_form_lower_bound"):
        "propext weightedBoundEquiv",
}


def whole_modules(directory, table):
    """Validate every row against both files, then replay the complete table in Lean."""
    if set(table) != WHOLE_MODULES:
        raise SystemExit("Unexpected modules in effective-roth.tsv")
    pairs = []
    transports = []
    drafts = {}
    # P.M11173 and two other modules share these two implementations.
    shared = {
        "EffectiveRothReading.formNorm_nonneg": {"P.M11173", "P.M69746"},
        "EffectiveRothReading.one_le_formNorm": {"P.M11173", "P.M94612"},
    }
    seen = {}
    for module, rows in table.items():
        source = declarations(module, original(directory, module))
        if len(rows) != len(source) or {r["source_line"] for r in rows} != source.keys():
            raise SystemExit(f"Incomplete or duplicate mapping in {module}")
        for row in rows:
            if row["project"] != "project-11" or row["source_module"] != module:
                raise SystemExit(f"Unexpected source in {module}")
            a, b = row["source_name"], row["reading_name"]
            check_reference(source, module, row["source_line"], row["kind"], a)
            path = (ROOT / row["reading_file"]).resolve()
            if path.suffix != ".lean" or not path.is_relative_to(ROOT / "EffectiveRoth"):
                raise SystemExit(f"Unexpected reading file for {b}")
            if path not in drafts:
                drafts[path] = declarations(path, path.read_text(encoding="utf-8"))
            check_reference(drafts[path], path, row["reading_line"], row["kind"], b)
            providers = seen.setdefault(b, set())
            if providers and (module in providers or providers | {module} != shared.get(b)):
                raise SystemExit(f"Repeated reading {b}")
            providers.add(module)
            if module == "P.M11173" and a == "w403962.w926509.w199718":
                a += "_m11173"  # Same private name as P.M69746. See comparisons().
            if (a, b) in TRANSPORT:
                transports.append(f"example : (type_of% @{a}) = (type_of% @{b}) := {TRANSPORT[a, b]}")
            else:
                pairs.append((a, b))
    if len(transports) != len(TRANSPORT):
        raise SystemExit("Missing a weighted record comparison")
    # Keep the original examples, specialization and prerequisite checks.
    all_pairs = list(dict.fromkeys([*PAIRS, *pairs]))
    return "\n".join([
        "import EffectiveRoth", "import Lean", "import Mathlib.Computability.Partrec",
        comparisons(directory, all_pairs),
        "section", "set_option smartUnfolding false", "set_option maxHeartbeats 2000000",
        *transports, "end",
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
        print("Replayed the selected project 11 excerpts and compared the listed Effective Roth "
              "declarations. The final corollary uses the proved elimination lemma and assumes the "
              "two-stage prime-selection bound used for rational abc.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
