/- Reading edition
P.M25770 (project-08) · The two curve theorems used by the uniform Mordell statements
Line numbers in this note refer to the archive.
Both results are stated for a smooth curve `C` over a number field `F`, encoded as
`SmoothCurveData F`. Write `g = C.genus2` and `d = [F : ℚ]`.

- `importedUniformMordellCount` (line 7): `RationalPointBoundByGenusAndDegree
  sixteenJumpPointBound`. If `2 ≤ g`, then `#C(F) ≤ G₁₆ (g + d)`. Here
  `G₁₆ = jump2^[16] (fun b => ack (4 * b + 21) (b + 5))` is defined in P.M33361.
- `importedUniformModelTheorem` (line 9): `ManyPointsGiveBoundedModel manyPointsModelConstant`.
  If `2 ≤ g` and `C` has more than `ack 18 (g + 5)` rational points, then `C` has a plane
  model `P : F[X][X]` of degree at most `ack 18 (g + 5)` whose height is at most
  `ack 18 (g + d + 5) · (1 + log |disc F|)`.

Each is a one-line application of a transfer lemma from P.M46015 to the
function-field statement proved in P.M33361:
- the point count uses `point_bound_sixteen_jumps`
- the model bound uses `curve_model_height_bound_ack_eighteen`

Both transfers go through the comparison `curveFieldComparison` between curves and function
fields. See Guides/UniformMordellCount.md for the full chain.
-/

import P.Curves.C.CurveBoundsViaFunctionFields
import P.Curves.S.ShafarevichBaseInputProjections

namespace ArithmeticCore.SmoothCurveData
open CurveBounds2

theorem importedUniformMordellCount : RationalPointBoundByGenusAndDegree sixteenJumpPointBound := imported_uniform_points_of_count curveFieldComparison point_bound_sixteen_jumps

theorem importedUniformModelTheorem : ManyPointsGiveBoundedModel manyPointsModelConstant := many_points_model_of_input curveFieldComparison curve_model_height_bound_ack_eighteen

end ArithmeticCore.SmoothCurveData
