/- Reading edition
States the conjunction of the Siegel reduction, theta base level, Galois twist, ratio
height and algebraic relation properties needed by the main argument.
-/

import P.Siegel.T.ThetaLevelBoundsPart2
import P.Siegel.T.ThetaRatioHeightBoundAssemblyPart2
import P.Siegel.T.ThetaAlgebraicRelationsAssemblyPart2

set_option autoImplicit false

namespace Siegel2.N

theorem closure_subset2 : SiegelReductionBound2 ∧ ThetaBaseLevelProperty ∧ GaloisThetaTwistProperty ∧ ThetaRatioHeightBound2 (heightLevel PolynomialHeightBounds.size) (heightCoefficient PolynomialHeightBounds.size) (heightExponent2 PolynomialHeightBounds.size) ∧ ThetaAlgebraicRelationProperty relationLevel rel :=
  ⟨siegel_reduction_bounds, level_divisibility_consequences, galois_action_on_theta_values, ratio_height_bound_holds, algebraic_relation_property_holds⟩

end Siegel2.N
