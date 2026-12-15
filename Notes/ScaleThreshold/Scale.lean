import Notes.ScaleThreshold.Proof

/-! # The numerical conditions shared by two scale constructions -/

namespace ScaleThreshold

-- Project 11 · P.M69332 · lines 6–23. Project 01 · P.M70776 · lines 66–74.
def order (M n : ℕ) := max (max n 10) M
def scale (M n : ℕ) := 17 * 1755 ^ n + order M n + 5
def multiplier (n : ℕ) := 1729 * 2 ^ n
def growth (M n : ℕ) := max (scale M n * multiplier n) (10 * ((n + 4) * 10 + 21))
def combined (M n : ℕ) := growth M n + 10 * (scale M n + 30) + scale M n * multiplier n

/-- Collect the terms left after removing the square of the combined exponent. -/
def remainder (M n : ℕ) := 10 ^ 6 * (order M n + 1) ^ 3 + growth M n + 11 * n + 20 + 10 ^ 30

def threshold (M n : ℕ) := cutoff (combined M n) (remainder M n)

theorem improvement (M n : ℕ) :
    threshold M n < 3 ^ (combined M n ^ 2 + remainder M n) := by
  apply cutoff_lt
  · unfold combined
    positivity
  · unfold remainder
    positivity

-- Project 11 · P.M23956 · lines 12–18 and 46. Project 01 · P.M75260 · lines 9–15 and 36.
/-- The two archive records use different field names for the same inequalities. -/
structure Bounds (M n : ℕ) (J : ℝ) : Prop where
  minimum : 10 ^ 30 ≤ Real.log J
  cubic : 10 ^ 6 * ((order M n : ℝ) + 1) ^ 3 ≤ Real.log J
  product : Real.log J ^ (scale M n * multiplier n) ≤ J
  large : 20 ≤ J
  scale_ge : 20 ≤ scale M n
  lower : ∀ c : ℝ, c ≤ M →
    (growth M n : ℝ) ≤ Real.log J ∧ 11 * (n : ℝ) + 20 ≤ Real.log J ∧ c ≤ Real.log J ^ 2
  growth_pow : Real.log J ^ growth M n ≤ J
  scale_pow : Real.log J ^ (10 * (scale M n + 30)) ≤ J

-- Project 11 · P.M69332 · lines 25–65. Project 01 · P.M32469 · lines 39–86.
/-- The smaller threshold supplies all three powers and all the lower bounds. -/
theorem bounds (M n : ℕ) (J : ℝ) (hJ : (threshold M n : ℝ) ≤ J) : Bounds M n J := by
  obtain ⟨ht, powers⟩ := above (combined M n) (remainder M n) J
    (by unfold remainder; omega) hJ
  have minimum : (10 : ℝ) ^ 30 ≤ Real.log J := by
    have h : 10 ^ 30 ≤ remainder M n := by unfold remainder; omega
    exact (by exact_mod_cast h : (10 : ℝ) ^ 30 ≤ remainder M n).trans ht
  have one : 1 ≤ Real.log J := le_trans (by norm_num) minimum
  have cubic : 10 ^ 6 * ((order M n : ℝ) + 1) ^ 3 ≤ Real.log J := by
    have h : 10 ^ 6 * (order M n + 1) ^ 3 ≤ remainder M n := by unfold remainder; omega
    exact le_trans (by exact_mod_cast h) ht
  refine ⟨minimum, cubic, powers _ (by unfold combined; omega), ?_, ?_, ?_,
    powers _ (by unfold combined; omega), powers _ (by unfold combined; omega)⟩
  · have h := Real.add_one_le_exp (Real.log J)
    have pos : 0 < J := lt_of_lt_of_le (by unfold threshold cutoff; positivity) hJ
    rw [Real.exp_log pos] at h
    linarith
  · have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold scale order
    omega
  · intro c hc
    refine ⟨le_trans ?_ ht, le_trans ?_ ht, ?_⟩
    · exact_mod_cast (show growth M n ≤ remainder M n by unfold remainder; omega)
    · exact_mod_cast (show 11 * n + 20 ≤ remainder M n by unfold remainder; omega)
    have hM : (M : ℝ) ≤ order M n := by exact_mod_cast le_max_right (max n 10) M
    calc
      c ≤ (order M n : ℝ) := hc.trans hM
      _ ≤ (order M n : ℝ) + 1 := by linarith
      _ ≤ ((order M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by simp) (by norm_num)
      _ ≤ 10 ^ 6 * ((order M n : ℝ) + 1) ^ 3 :=
        le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ Real.log J := cubic
      _ ≤ Real.log J ^ 2 := le_self_pow₀ one (by norm_num)

end ScaleThreshold
