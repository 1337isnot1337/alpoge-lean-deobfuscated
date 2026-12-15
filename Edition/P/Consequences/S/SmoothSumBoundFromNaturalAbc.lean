/- Reading edition
Uses an upper bound of 4ʸ for the radical of ab(a + b) to derive the smooth sum bound from
natural abc.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

theorem smooth_sum_bound_of_natural_abc : SmoothSumBoundOfNaturalAbc := by
  intro hprim ε K _ hK a b y ha hb hab hy
  have hMemRadical : (abcRadical (a * b * (a + b)) : ℝ) ≤ (4 : ℝ) ^ y := by
    exact_mod_cast hprim _ y (by positivity) hy
  have hc := hK a b (a + b) ha hb hab rfl
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * (abcRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    have : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
    linarith
  calc ((a + b : ℕ) : ℝ) ≤ K * (abcRadical (a * b * (a + b)) : ℝ) ^ (1 + ε) := hc
    _ ≤ K * ((4 : ℝ) ^ y) ^ (1 + ε) := by gcongr
    _ = K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

end ArithmeticResults
