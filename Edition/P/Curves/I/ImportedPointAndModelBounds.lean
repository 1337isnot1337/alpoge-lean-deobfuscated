/- Reading edition
Uses the function-field comparison to transfer two results to smooth curves of genus at
least two. A sixteenfold jump governs point counts, while an Ackermann function governs
models for curves with many points.
-/

import P.Curves.C.CurveBoundsViaFunctionFields
import P.Curves.S.ShafarevichBaseInputProjections

namespace ArithmeticCore.SmoothCurveData
open CurveBounds2

theorem importedUniformMordellCount : ImportedUniformPoints ackermannBound4 := imported_uniform_points_of_count cmFieldPropertiesProof degree_bound2

theorem importedUniformModelTheorem : importedUniformModel strongBound2 := many_points_model_of_input cmFieldPropertiesProof curve_model_height_bound_ack_eighteen

end ArithmeticCore.SmoothCurveData
