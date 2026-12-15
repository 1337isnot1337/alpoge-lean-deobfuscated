/- Reading edition
Combines uniform bounds, higher genus input, small model results and plane genus results
to prove pointed height bounds whenever the curve with marked points is hyperbolic,
meaning 2g + n > 2.
-/

import P.Curves.D.DivisorFormsAssembly
import P.Curves.S.ShafarevichFinalCorollaries
import P.Curves.M.MainResultAssembly

namespace ArithmeticCore.SmoothCurveData

theorem importedPointedHeight (g n : ℕ) (hStable17 : 2 < 2 * g + n) : PointedHeight2 g n :=
  uniform_statement_of_inputs conclusion_of_uniform_bounds positive_genus_divisor_reduction genus_zero_line_reductions genus_one_divisor_reduction higher_genus_input importedMixedShimuraHeightsProof importedSmallModelProof plane_genus_comparison g n
    hStable17

end ArithmeticCore.SmoothCurveData
