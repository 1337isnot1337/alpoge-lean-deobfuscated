/- Reading edition
Derives computable uniform root, separation and superelliptic bounds from the combined
explicit bounds and the logarithmic Wronskian valuation bound.
-/

import P.GeometricBounds.C.CombinedArithmeticBoundAssembly
import P.GeometricBounds.L.LogWronskianValuationProof
import P.GeometricBounds.A.ArithmeticLatticeEstimatesBundle
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundle

namespace ArithmeticCore.MilnorWood2

theorem computable_uniform_bounds : ComputableUniformBound :=
  CombinedExplicitBoundsForm.combined_bound_of_log_wronskian CombinedExplicitBoundsForm.log_jacobian_and_span_steps CombinedExplicitBoundsForm.basicSubs log_wronskian_valuation_bound

end ArithmeticCore.MilnorWood2
