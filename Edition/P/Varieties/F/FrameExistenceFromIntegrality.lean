/- Reading edition
Derives existence of valuation frames over ℚ for algebraically independent tuples from the
core package and an integrality bound for Jacobian frame expressions, via the top-level
reduction.
-/

import P.Varieties.F.FrameExistenceReduction
import P.Varieties.S.SupportingSmallValuationLemmas
set_option autoImplicit false
namespace ProjectiveVarieties2.K
theorem frame_existence_of_integral_bound : ImportedAssumptions → UniformIntegralityBound → RationalFrameIntegrality := fun o hHyp => FrameReduction2.top o hHyp B.jacobian_encoding.exists_eval_det_ne_zero_of_indep
end ProjectiveVarieties2.K
