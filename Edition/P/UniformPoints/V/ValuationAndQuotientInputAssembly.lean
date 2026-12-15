/- Reading edition
Derives a further valuation framework condition from a base supplement, valuation
coordinate properties and the existence of a weight zero quotient.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.V.ValuationsOfJacobiansAndDerivations
set_option autoImplicit false

namespace UniformPoints2.JacobianValuationBounds.W

theorem log2 (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformPoints2.W.JacobianOrPowerRatioBasis :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _ _ d u h => jacobian_bound_or_power_ratios left_supplement_of_base dvr_of_transcendence_center shiftDerivation f d u h

end UniformPoints2.JacobianValuationBounds.W
