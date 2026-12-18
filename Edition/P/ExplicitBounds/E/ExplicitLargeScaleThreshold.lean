/- Reading edition
Defines T = largeScaleThreshold M n = 3^(thresholdExponent M n). For T ≤ J, 1 ≤ log
3 and pow_le_exp_of_sq_le give log J bounds and LargeScaleConditions for c₀ ≤ M.
-/

import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData
import P.ExplicitBounds.E.ExponentialPowerBounds

namespace ArithBounds

def orderCutoff (M n : ℕ) : ℕ := max (max n 10) M

def scaleExponent (M n : ℕ) : ℕ := 17 * 1755 ^ n + orderCutoff M n + 5

def exponentMultiplier (n : ℕ) : ℕ := 1729 * 2 ^ n

def growthExponent (M n : ℕ) : ℕ :=
  max (scaleExponent M n * exponentMultiplier n) (10 * ((n + 4) * 10 + 21))

def combinedExponent (M n : ℕ) : ℕ :=
  growthExponent M n + 10 * (scaleExponent M n + 30) +
    scaleExponent M n * exponentMultiplier n

def thresholdExponent (M n : ℕ) : ℕ :=
  combinedExponent M n ^ 2 + 10 ^ 6 * (orderCutoff M n + 1) ^ 3 + growthExponent M n +
    11 * n + 20 + 10 ^ 30

def largeScaleThreshold (M n : ℕ) : ℕ := 3 ^ thresholdExponent M n

theorem bounds_of_largeScaleThreshold_le (M n : ℕ) (J : ℝ) (hThresholdLeJ : (largeScaleThreshold M n : ℝ) ≤ J) :
    minLogScale ≤ Real.log J ∧ 10 ^ 6 * ((orderCutoff M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (scaleExponent M n * exponentMultiplier n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      LargeScaleConditions n (scaleExponent M n) (growthExponent M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have hThreePowLe : (3 : ℝ) ^ thresholdExponent M n ≤ J := by
    rw [largeScaleThreshold, Nat.cast_pow, Nat.cast_ofNat] at hThresholdLeJ
    exact hThresholdLeJ
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) hThreePowLe
  have hR : (thresholdExponent M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) hThreePowLe
    rw [Real.log_pow] at h
    nlinarith [one_le_log_three, (thresholdExponent M n).cast_nonneg (α := ℝ)]
  simp only [thresholdExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (growthExponent M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (combinedExponent M n : ℝ) ^ 2 := by positivity
  have hm : (orderCutoff M n : ℝ) + 1 ≤ (orderCutoff M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(orderCutoff M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have hPowLeJ : ∀ a ≤ combinedExponent M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (pow_le_exp_of_sq_le t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : combinedExponent M n = growthExponent M n +
      10 * (scaleExponent M n + 30) + scaleExponent M n * exponentMultiplier n := rfl
  refine ⟨ht, by linarith, hPowLeJ _ (by omega), fun c₀ hc₀ => ?_⟩
  have hJ20 : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ scaleExponent M n := by
    have : 10 ≤ orderCutoff M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold scaleExponent
    omega
  have hM : (M : ℝ) ≤ orderCutoff M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, hJ20, hb, ⟨by linarith, by linarith, by linarith⟩, hPowLeJ _ (by omega),
    hPowLeJ _ (by omega)⟩

end ArithBounds
