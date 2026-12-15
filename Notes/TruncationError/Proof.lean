import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Grid truncation in the argument of Alpöge, Anonymous and Claude.
We change the two numerical estimates in project 11, P.M07064, lines 9–43.
-/

namespace TruncationError

-- Project 11 · P.M07064 · lines 12–13, 19–36 · adapted
/-- Bound the second summand by the first. Group the ternary choices in blocks of 100. -/
theorem second_le_first {N A u d : ℕ} (hN : N ≤ 100 * A) (hu : 1 ≤ u) (hd : 952 ≤ d) :
    (3 : ℝ) ^ N * (1 / 2 ^ (d * u)) ^ A * (2 ^ (8 * u)) ^ (N - A) ≤ 1 / 2 ^ A := by
  have choices : (3 : ℝ) ^ N ≤ 2 ^ (159 * A) := by
    calc
      _ ≤ (3 : ℝ) ^ (100 * A) := pow_le_pow_right₀ (by norm_num) hN
      _ ≤ _ := by
        rw [pow_mul, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) A
  -- At most 99A factors remain after the first A.
  have remaining : N - A ≤ 99 * A := by omega
  have budget : 159 * A + 8 * u * (N - A) + A ≤ d * u * A := by
    calc
      _ ≤ 159 * (u * A) + 8 * u * (99 * A) + u * A := by
        have : A ≤ u * A := Nat.le_mul_of_pos_left A hu
        gcongr
      _ = 952 * u * A := by ring
      _ ≤ _ := by gcongr
  rw [one_div_pow, ← pow_mul, ← pow_mul, mul_one_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2 : ℝ) ^ (159 * A) * 2 ^ (8 * u * (N - A)) * 2 ^ A := by gcongr
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_two budget

-- Project 11 · P.M07064 · lines 14–18, 39–43 · adapted
/-- The remainder is at most 99. For q ≥ 2 this gives 2N ≤ 299q. -/
theorem blocks_cover {N : ℕ} {x : ℝ} (hx : 1 ≤ x) (hN : 216 * x ≤ N) :
    x ≤ (N / 100 : ℕ) * Real.log 2 := by
  have large : 216 ≤ N := by exact_mod_cast (show (216 : ℝ) ≤ N by linarith)
  have bound : 2 * (N : ℝ) ≤ 299 * (N / 100 : ℕ) := by
    exact_mod_cast (show 2 * N ≤ 299 * (N / 100) by omega)
  calc
    x ≤ (N / 100 : ℕ) * (299 / 432 : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)

/-- At N = 299, n = 1 and C = 299/215, 215 fails for the block comparison alone. -/
theorem blocks_fail_at_215 :
    let N : ℕ := 299
    let n : ℕ := 1
    let C : ℝ := 299 / 215
    1 ≤ n ∧ 1 ≤ C ∧ 215 * (C * n) ≤ N ∧ (N / 100 : ℕ) * Real.log 2 < C * n := by
  norm_num
  linarith [Real.log_two_lt_d9]

-- Project 11 · P.M07064 · lines 9–43 · adapted
/-- The two summands together cost one fewer power of two than either bound. -/
theorem truncation_bound {u N n d : ℕ} {C : ℝ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hd : 952 ≤ d) (hN : 216 * (C * n) ≤ N) :
    (1 : ℝ) / 2 ^ (N / 100 + 1) +
      3 ^ N * (1 / 2 ^ (d * u)) ^ (N / 100 + 1) * (2 ^ (8 * u)) ^ (N - (N / 100 + 1)) ≤
      Real.exp (-C * n) := by
  have hx : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hn)
  have tail := second_le_first (N := N) (A := N / 100 + 1) (by omega) hu hd
  refine (add_le_add le_rfl tail).trans ?_
  calc
    _ = Real.exp (-((N / 100 : ℕ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, pow_succ]
      field_simp
      norm_num
    _ ≤ _ := by rw [neg_mul]; exact Real.exp_le_exp.mpr (neg_le_neg (blocks_cover hx hN))

-- Project 11 · P.M07064 · w357961.v816579.w410888.w739441 · lines 9–43 · adapted
theorem source_bound {u N n : ℕ} {C : ℝ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hN : 400 * (C * n) ≤ N) :
    (1 : ℝ) / 2 ^ (N / 100 + 1) +
      3 ^ N * (1 / 2 ^ (1100 * u)) ^ (N / 100 + 1) * (2 ^ (8 * u)) ^ (N - (N / 100 + 1)) ≤
      Real.exp (-C * n) :=
  truncation_bound hu hn hC (by decide) (le_trans (by gcongr; norm_num) hN)

end TruncationError
