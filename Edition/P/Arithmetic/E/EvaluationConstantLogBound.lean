/- Reading edition
Proves the elementary estimate (q/m)·log((2n+1)^(2n)·q^m) ≤ 8(n+1)³ whenever 0 < m and q,
m ≤ n, by cases on q and logarithm bounds.
-/

module
public import P.Arithmetic.T.TangentFormMinorSupportingStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

theorem log_factor_le_cubic : LogFactorCubicBound := by
  intro n q m hm hQLeN hmn
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    positivity
  have hMPos : (0 : ℝ) < m := by exact_mod_cast hm
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast hQLeN
  have hmn' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hLogEq : Real.log ((2 * n + 1) ^ (2 * n) * q ^ m : ℝ) =
      (2 * n : ℕ) * Real.log (2 * n + 1) + m * Real.log q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [hLogEq]
  push_cast
  have h1 : Real.log (2 * n + 1 : ℝ) ≤ 2 * n := by
    have := Real.log_le_sub_one_of_pos (x := 2 * (n : ℝ) + 1) (by positivity)
    linarith
  have hLogNonneg : 0 ≤ Real.log (2 * n + 1 : ℝ) := Real.log_nonneg (by linarith)
  have h2 : Real.log q ≤ n := by
    have := Real.log_le_sub_one_of_pos (x := (q : ℝ)) (by linarith)
    linarith
  have h2' : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hOneLeQ
  have hx : (q : ℝ) / m ≤ n := by
    rw [div_le_iff₀ hMPos]
    nlinarith
  have hxm : (q : ℝ) / m * m = q := div_mul_cancel₀ _ hMPos.ne'
  have hsplit : (q : ℝ) / m * (2 * n * Real.log (2 * n + 1) + m * Real.log q) =
      (q : ℝ) / m * (2 * n) * Real.log (2 * n + 1) + (q : ℝ) / m * m * Real.log q := by ring
  rw [hsplit, hxm]
  have hA : (q : ℝ) / m * (2 * n) * Real.log (2 * n + 1) ≤ n * (2 * n) * (2 * n) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hx (by positivity)) h1 hLogNonneg (by positivity)
  have hB : (q : ℝ) * Real.log q ≤ n * n := mul_le_mul hqn' h2 h2' hn
  nlinarith [hn, sq_nonneg (n : ℝ)]

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
