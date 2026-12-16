/- Reading edition
Combines the local estimates to bound the truncated height. Writing B for the
place bound at g and j, the error term is B times the sum of d(1 + log d)^B and L.
-/

import P.Arithmetic.U.UniformVarietyHeightEstimates
import P.Arithmetic.W.WeilFunctionHeightBoundTransfer

namespace ArithmeticCore.VarietyHeights
open ArithmeticCore.V.AtlasAssembly

theorem main_bound_log_power : GlobalTruncatedHeightBound atlasSmallPointTowerBound (fun g j _ => atlasPlaceTowerBound g j) fun g j d L =>
    atlasPlaceTowerBound g j * (d * (1 + Real.log d) ^ atlasPlaceTowerBound g j + L) :=
  global_height_bound_of_local_bounds explicit_atlas_and_small_point_bounds.2 uniform_log_divisor_height_bound

end ArithmeticCore.VarietyHeights
