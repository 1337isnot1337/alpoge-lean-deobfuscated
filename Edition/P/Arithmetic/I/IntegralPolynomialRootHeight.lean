/- Reading edition
Bounds the logarithmic height of a number field root of a nonzero integral polynomial in
terms of its degree and coefficient bounds.
-/

import P.Arithmetic.I.IntegralModelsAndGoodReductionBounds
import P.Arithmetic.I.IntegralPolynomialRootHeightBound

namespace ArithmeticCore.EffectiveDiophantineBounds

theorem root_height_bound_from_log_house : RootHeightBoundFromLogHouse := by
  intro n F _ _ A t L hA _ hL ht
  have h0 : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) (hL 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (PlaneModel2.ht_root_le_of_log_house_coeff_le hA hL ht).trans ?_
  nlinarith

end ArithmeticCore.EffectiveDiophantineBounds
