/- Reading edition
A height estimate and lifts give uniform prime selection. With the stated reductions, one
cutoff gives rational abc and its log gap. A coefficient bound gives number field abc.
-/

import P.ExplicitBounds.N.NullVanishingFromLengthWitnesses
import P.ExplicitBounds.P.PrimeSelectionTransfer
import P.PrimeSelection.U.UniformHeightConductorParameters
import P.PrimeSelection.E.ExplicitGrowthPrimeWitnessReduction
import P.PrimeSelection.I.IntermediateScaleAndCutoffBounds
import P.PrimeSelection.S.ShiftedRuleCountingReduction
import P.PrimeSelection.E.ExplicitPowerOfTwoBounds
import P.Elimination.W.WittGridExtensionAndElimination
import P.AuxiliaryPolynomials.A.AuxiliaryPolynomialAndCertificateAssembly
import P.AdditionalResults.S.SharperTowerAbcStatements

namespace ArithmeticCore.PrimeBounds

variable (hAuxiliaryEstimate : AuxiliaryEstimate auxiliaryHeight) (lifts : E.PrimeLifting.LiftFamily)
include hAuxiliaryEstimate lifts

theorem uniform_prime_selection_bound : AbcCriteria.UniformBound PrimeSelectionVanishing (enlargeGrowth explicitGrowth) :=
  assemble_uniform_bound
    PolynomialElimination.extend_from_bounded_grid @hAuxiliaryEstimate
    apply_rule_with_height
    ArithBounds.DiscreteRules.local_polynomial_bound
    ArithBounds.WeightedHomogenization.transfer_to_prime_selection
    (rule_of_scale_and_sizes choose_scale (realize_sizes_of_lifts @lifts))

theorem combine_abc_estimates
    (deriveLogBound : ∀ B, AbcCriteria.UniformBound PrimeSelectionVanishing B →
      ∀ j, 2 ≤ j → AbcCriteria.LogRadicalLowerBoundAboveCutoff j (AbcCriteria.cutoffAt B j))
    (size : AbcCriteria.SizeBound) (nat : AbcCriteria.ThresholdReduction) (h : AbcCriteria.LogGapReduction) :
    StatementData.RationalAbcInequality ∧ StatementData.AbcLogarithmicGap :=
  have above := deriveLogBound _ (uniform_prime_selection_bound @hAuxiliaryEstimate @lifts)
  ⟨natural_inequality_tower above (cutoff_of_height size height_bound) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_gap_12_78 above (cutoff_of_height size height_bound) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem number_field_abc_of_coefficient_bound (hCoefficientBound : HeightConductorCoefficientBound) : StatementData.NumberFieldAbcDoubleTower := fun d t F _ _ hF x h0 h1 =>
  (height_conductor_of_uniform_bound
    (AuxiliaryPolynomials.certificate_family_of_elimination PolynomialElimination.elim)
    (uniform_prime_selection_bound @hAuxiliaryEstimate @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hCoefficientBound d t))
      (zero_le_one.trans (ArithBounds.one_le_onePlusLogAbsDiscriminant F))))

end ArithmeticCore.PrimeBounds
