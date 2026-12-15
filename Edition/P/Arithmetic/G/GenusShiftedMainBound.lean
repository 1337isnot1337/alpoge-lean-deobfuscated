/- Reading edition
Establishes the main bound with exponent the tower bound at shifted genus g + d and
additive error, by combining a small pair bound with an imported estimate.
-/

import P.Arithmetic.L.LangBoundsToEffectiveHeightEstimates
import P.Arithmetic.W.WeilFunctionHeightBoundTransfer

namespace ArithmeticCore.VarietyHeights
open ArithmeticCore.V.AtlasAssembly

theorem main_bound_genus_shift : GlobalTruncatedHeightBound atlasSmallPointTowerBound (fun g j d => atlasPlaceTowerBound (g + d) j) fun g j d L => L + atlasPlaceTowerBound (g + d) j :=
  global_height_bound_of_local_bounds explicit_atlas_and_small_point_bounds.2 degree_dependent_log_divisor_bound

end ArithmeticCore.VarietyHeights
