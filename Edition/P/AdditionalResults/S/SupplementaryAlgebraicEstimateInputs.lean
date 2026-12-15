/- Reading edition
Collects polynomial bounds, uniform Nullstellensatz certificates, regular system lifting
and explicit factor and point height estimates for subsequent arguments.
-/

import P.AdditionalResults.P.PowerTowerBoundCalculus
import P.AdditionalResults.E.ExplicitDynamicalHeightCorollaries
set_option autoImplicit false

namespace SupplementaryConsequences
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars ArithmeticCore.ExtendedVars.PrimeDefects

theorem shiftedVertexProduct : PolynomialBoundProperties := polynomial_bound_properties2
theorem exists_basis_rank_le_card_sq : HeightGrowth.ConstructibleSolvability := HeightGrowth.certificate_from_nullstellensatz_holds PointBounds2.nullstellensatz_effective_holds
theorem small : HeightGrowth.SmallHeightSolutionExists := MatchedGenerated.HeightGrowth.siegel_vanishing_step exists_basis_rank_le_card_sq
theorem regular_system_lift2 : Main7.SubstMap.RegularSystemExtension := Main7.SubstMap.regular_system_lift_holds
theorem descend_point_through_preimmersion (a : ℕ) : divisorHeightBound a (importedProjectiveLevelBound a 2) :=
  have s := RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3
  s.factor a _ _ (forward_step_projective_level_of_lt (i := 1) growth_properties_hold3) (of_forward_step_at_succ_level s a s.root 0) (of_forward_step_at_succ_level s a s.height 0)
theorem differenceQuotient : PointBounds2.QuotientMinorHeightBound fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := DynamicalHeightBounds.quotientMinorBound_tower

end SupplementaryConsequences
