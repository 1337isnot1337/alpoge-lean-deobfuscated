/- Reading edition
Shows that increasing the additive constant preserves the uniform number field height
bound by using the lower bound on the field factor.
-/

import P.Arithmetic.R.RationalHeightAndRadicalStatementsPart2
import P.Arithmetic.R.RelationDegreeAndHouseBoundsPart2

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore ArithmeticCore.HeightElimination

theorem uniform_height_bound_mono : HeightConductorBoundMono := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := one_le_lD2 F
  unfold onePlusLogAbsDiscriminant at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end ArithmeticCore.E.AdmissibleBounds
