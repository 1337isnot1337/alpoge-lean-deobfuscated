/- Reading edition
Combines Jacobson Morozov style inputs, coordinate step relations and finite index models
to derive the isogeny action on charts, then assembles the main statement from further
inputs.
-/

import P.PureShimura.F.FrobeniusOrbitsAndCollisionBounds
import P.PureShimura.C.CoherentCongruenceAndChartCloseness
import P.PureShimura.U.UniformCollisionAndRepresentatives

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B

theorem isogenyActsOnCharts_of_inputs (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) : A.IsogenyActsOnCharts := rational_acts_on_charts hAlgebra2 coordStepRel_spec hkLe3
theorem main_assembly_of_inputs (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) (red : AdaptedPolynomialBasis) (galoisConjugation_of_inputs : galoisConjugationProperties) : UniformPigeonholeCollision := collisionBound_of_large_primes hAlgebra2 coordStepRel_spec hkLe3 model_bound_of_growth_and_coordinates red galoisConjugation_of_inputs

end PureShimura2.LatticeModel.B
