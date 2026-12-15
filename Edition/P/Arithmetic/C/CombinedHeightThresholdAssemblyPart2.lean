/- Reading edition
Combines four parameterized height and reduction bound hypotheses to prove the aggregated
height threshold statement for the composite constant builder.
-/

import P.Arithmetic.B.BivariateAdjoinRootNormBaseChangePart2
import P.Arithmetic.B.BivariateHouseNormEstimatesPart2
import P.Arithmetic.R.RankPreservationOutsideExceptionalPrimesPart2
import P.Arithmetic.C.ConstantsOfTheCurveDerivationPart2
import P.Arithmetic.W.WittSpecializationBoundAssemblyPart2
import P.Arithmetic.D.DiscriminantAndHeightBoundAssemblyPart2
import P.Arithmetic.H.HomogeneousEvaluationAndReductionBoundsPart2
import P.Arithmetic.H.HeightThresholdAndComplexityEstimatesPart2
import P.Arithmetic.W.WeightedDegreeOfMonicFactorsPart2

namespace ArithmeticCore.D

theorem combined_threshold_of_components {cm countable_algebraicClosure_rat cg ci : ℕ → ℕ → ℕ → ℕ} (hm : IntegralModelReductionStatement cm) (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat)
    (hg : RankPreservingDenominatorStatement → NormMapCommutesStatement → NormCoeffBoundStatement quadBound → DivisorDegreeModPStatement cg) (hi : IrreducibleModPStatement ci) :
    HeightBoundStatement (combinedFactorBound (combinedConst cm countable_algebraicClosure_rat) (combinedHeightConstant cg ci) (eliminationHeightConstant quadBound)) :=
  height_bound_of_components (hm := hm) (hq := hq) (hr := map_bivariate_adjoin_root_norm) (hs := norm_coeff_bound_holds)
    (hDistConeLe := fun hm hq => combine_height_estimates hm hq) (h2 := exists_integer_preserving_rank) (hk := constant_mod_of_curve_derivation)
    (hg := hg) (hw := homogeneous_factor_bounds) (hi := fun _ _ _ _ _ => hi)
    (hCompose4 := fun hg hi => combine_specialization_bounds hg hi) (h4 := height_estimate_of_threshold_bounds _ _ _)
    (hClose4 := fun hr hs => reduction_bound_of_coefficient_bounds hr hs)

end ArithmeticCore.D
