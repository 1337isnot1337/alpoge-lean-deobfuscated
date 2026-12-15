/- Reading edition
Combines analytic frame coordinates, a valuation-uniformizer dichotomy,
transcendence-basis frame properties, multiplicative valuation-height bounds, and a
Jacobian or power-ratio basis hypothesis to deduce a uniform-points Galois weight descent
statement.
-/

import P.UniformPoints.G.GaloisDescentOfSectionDegreeBounds
import P.UniformPoints.R.RamificationAndValuationBounds
set_option autoImplicit false

theorem UniformPoints2.RamificationComparison.P.mul (left_supplement_of_base : UniformBounds2.AnalyticFrameCoordinates) (hFramework2 : UniformBounds2.jacobianBoundOrAdaptedBasis) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (hLocalJacobianBound : UniformBounds2.localJacobianBoundProperties) (size2 : UniformBounds2.JacobianOrPowerRatioBasis) : UniformPoints2.P.GaloisWeightDescent := by
  intro k K N _ _ _ _ _ _ _ _ hFg σ _ _ z D f
  exact UniformPoints2.RamificationComparison.P.reduction_main left_supplement_of_base hFramework2 dvr_of_transcendence_center hLocalJacobianBound size2 f
