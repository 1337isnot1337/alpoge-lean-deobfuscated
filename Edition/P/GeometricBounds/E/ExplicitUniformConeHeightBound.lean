/- Reading edition
Combines the two auxiliary parameter estimates with explicit tangent and radical bounds to
establish the uniform cone height bound ack 18 (s + 5).
-/

import P.GeometricBounds.A.AckermannConeHeightBoundReduction
import P.GeometricBounds.A.AuxiliaryParameterEstimateAssemblyPart2
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundle
import P.Vojta.E.ExplicitAtlasBoundConclusions

namespace ArithmeticCore.MilnorWood2.Cone

theorem uniform_cone_height_bound_ack : UniformConeHeightBound fun s => ack 18 (s + 5) :=
  cone_height_bound_of_explicit_inputs CombinedExplicitBoundsForm.log_jacobian_and_span_steps cone_height_reduction_steps V.AtlasAssembly.explicit_tangent_and_radical_bounds

end ArithmeticCore.MilnorWood2.Cone
