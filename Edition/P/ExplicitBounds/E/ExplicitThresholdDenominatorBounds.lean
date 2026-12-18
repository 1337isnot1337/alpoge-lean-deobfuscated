/- Reading edition
For 1 ≤ k, writes baseMargin k s = 1/D for integer D ≥ 2 and gridMultiplier k s =
k*D. For s ≤ a, bounds D and stageGrowthBound k s s by powers of 2k+2 via (2k+2)^4.
-/

import P.ExplicitBounds.P.PrimeDefectConstraintConstruction

namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2 PrimeDefectBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem baseMargin_eq_one_div_denominator (k s : ℕ) (hk : 1 ≤ k) :
    baseMargin k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hCastKNeZero : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : errorScale k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold errorScale; field_simp
  unfold baseMargin stageScale degreeFactor
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold errorScale
  push_cast
  field_simp
  ring

theorem two_le_baseMargin_denominator (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem gridMultiplier_eq_mul_denominator (k s : ℕ) (hk : 1 ≤ k) :
    gridMultiplier k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold gridMultiplier
  rw [baseMargin_eq_one_div_denominator k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem baseMargin_pos (k s : ℕ) (hk : 1 ≤ k) : 0 < baseMargin k s := by
  have hX2 := two_le_baseMargin_denominator k s hk
  have hCastProductPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [baseMargin_eq_one_div_denominator k s hk]
  exact one_div_pos.mpr hCastProductPos

section powers
variable {a k s : ℕ}

theorem quartic_sum_le_shifted_fourth (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) :=
      by ring
  omega

theorem baseMargin_denominator_le_power (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := quartic_sum_le_shifted_fourth k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem stageGrowthBound_le_power (hk : 1 ≤ k) (hs : s ≤ a) : stageGrowthBound k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) +
    (4 * a + 11)) := by
  have hOneLeCastK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * errorScale k) = 4 * (k : ℝ) ^ 4 := by
    unfold errorScale; field_simp; ring
  have hc : stageScale k s 1 * errorScale k = 20 * (k : ℝ) ^ 2 * baseMargin k s := by
    unfold baseMargin; field_simp
  have q := quartic_sum_le_shifted_fourth k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (baseMargin_denominator_le_power hk hs)
  unfold stageGrowthBound
  rw [he, hc, baseMargin_eq_one_div_denominator k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end ArithBounds.DiscreteRules
