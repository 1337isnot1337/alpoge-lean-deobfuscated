/- Reading edition
Uses the ground relation to transfer the stated condition from the M formulation to the X
formulation for the same scheme.
-/

import P.SpecialPoints.G.GroundScaleGrowthAndExpansion
import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds
import P.SpecialPoints.F.FrobeniusLiftAndConductorSpecs

theorem PureShimuraBounds2.J.x_of_ground_relation_and_m {F : J.Sc} {S : PureShimura2.Scheme2} (g : MonotoneWithAckermannLowerBound F) (h : M.EffectiveConductorInertiaBound F S) : X.EffectiveConductorInertiaBound F S := fun D R s e =>
  (h D R s e).imp fun _ c => ⟨c.1, D.n, s.2.1.1.trans (J.le_ground_apply g R), c.2⟩
