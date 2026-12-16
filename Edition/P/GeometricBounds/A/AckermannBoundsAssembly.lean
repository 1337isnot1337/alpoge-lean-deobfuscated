/- Reading edition
Combines explicit combined bound inputs with the logarithmic Wronskian valuation bound to
establish the uniform root, separation and superelliptic bounds with Ackermann-type
constants.
-/

import P.GeometricBounds.A.AckermannBoundAssemblyFromArithmetic
import P.GeometricBounds.L.LogWronskianValuationProof
import P.GeometricBounds.A.ArithmeticLatticeEstimatesBundle
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundle
import P.Arithmetic.M.MainBoundsFromIngredients

namespace ArithmeticCore.MilnorWood2

theorem uniform_bound : AckermannUniformBounds :=
  (CombinedExplicitBoundsForm.assemble_ackermann_bounds CombinedExplicitBoundsForm.log_jacobian_and_span_steps CombinedExplicitBoundsForm.basicSubs log_wronskian_valuation_bound).1 EffectiveTranscendence.main_period_specialization_bound

end ArithmeticCore.MilnorWood2
