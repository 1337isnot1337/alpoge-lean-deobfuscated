import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The explicit growth function and an intermediate scale

The candidate for t is the positive K-th root of J. To show that √t
dominates a power of log J, write log t = 4nx. The assumption on J forces
x ≥ 25n. This makes the degree-twelve term of the exponential series large
enough to dominate the cubic expression used below.
-/

namespace RationalAbcReading

-- Project 11 · P.M69332 · lines 6–6
def orderCutoff (M n : ℕ) : ℕ := max (max n 10) M

-- Project 11 · P.M54950 · lines 15–15
def growthParameter (n : ℕ) : ℕ := 84 * n + 94 + orderCutoff 2000 n

-- Project 11 · P.M12451 · lines 6–6
def explicitGrowth (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (growthParameter n * 530)

-- Project 11 · P.M12451 · lines 17–18
def IntermediateScaleBound : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (growthParameter n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (growthParameter n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t

-- Project 11 · P.M74499 · lines 6–67
theorem growthExponent_le_linear {n : ℕ} (hn : 0 < n) : growthParameter n * 530 ≤ 2 ^ 21 * n := by
  unfold growthParameter orderCutoff
  omega

theorem intermediateScaleBound : IntermediateScaleBound := by
  intro n Q J hn hQ hLower
  have hExponent := growthExponent_le_linear hn
  have hK0 : 0 < growthParameter n * 530 := by unfold growthParameter; omega
  generalize growthParameter n * 530 = K at hLower hExponent hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hExponentReal : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast hExponent
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have hBasePos : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  -- Choose y = log J / K, so that t = exp y has the required K-th power.
  have hJPos : 0 < J := (pow_pos hBasePos _).trans_le hLower
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log hBasePos, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos hBasePos _) hLower
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have hLogScale : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith) hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log hJPos], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have hxLower : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  -- Retain a single positive term of the exponential series.
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x := Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have hCubic : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul hxLower hxLower (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have hHalfExp : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right hExponentReal (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x := mul_le_mul_of_nonneg_right hHalfExp (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have hLogBase : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  -- One factor covers the coefficient five and the rest covers the n-th power.
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (hHalfExp.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ hLogBase base n) (pow_nonneg hLogBase n)
    (Real.exp_pos _).le

end RationalAbcReading
