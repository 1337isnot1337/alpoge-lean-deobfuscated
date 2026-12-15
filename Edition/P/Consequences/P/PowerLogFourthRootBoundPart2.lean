/- Reading edition
Shows that for d ≥ 1, X ≥ 10⁵⁰d and a prime p > X^(640d), the quantity X^(65d) times (log
p)^(8d+3) stays below the fourth root of p.
-/

module
public import P.Consequences.L.LogPowerVersusEighthRootPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem pow_mul_log_pow_lt_fourth_root {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 10 ^ 50 * d ≤ X) {p : ℕ}
    (hp : X ^ (640 * d) < p) : X ^ (65 * d) * log p ^ (8 * d + 3) < (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX1 : 1 ≤ X := by
    have hEtaBound : (1 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have hXNonneg : 0 ≤ X := by linarith
  have hXPowGeOne : 1 ≤ X ^ (640 * d) := one_le_pow₀ hX1
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have hqPos : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hqPowEight : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have hXPowLtQ : X ^ (80 * d) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 hqPos.le ?_
    rw [hqPowEight, ← pow_mul]
    have h : 80 * d * 8 = 640 * d := by ring
    rw [h]
    exact hp
  have hLogBound := log_pow_le_rpow_eighth hp1 (8 * d + 3)
  rw [← hq] at hLogBound
  have hc : (8 * ((8 * d + 3 : ℕ) : ℝ)) ≤ X := by
    push_cast
    have hEtaBound : (88 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have hc0 : (0 : ℝ) ≤ 8 * ((8 * d + 3 : ℕ) : ℝ) := by positivity
  have hConstLe : (8 * ((8 * d + 3 : ℕ) : ℝ)) ^ (8 * d + 3) ≤ X ^ (11 * d) :=
    (pow_le_pow_left₀ hc0 hc _).trans (pow_le_pow_right₀ hX1 (by omega))
  have hLogPowLe : log p ^ (8 * d + 3) ≤ X ^ (11 * d) * q :=
    hLogBound.trans (mul_le_mul_of_nonneg_right hConstLe hqPos.le)
  have hXPowMulLe : X ^ (65 * d) * X ^ (11 * d) ≤ X ^ (80 * d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hq4 : (p : ℝ) ^ (1 / 4 : ℝ) = q * q := by
    rw [hq, ← Real.rpow_add (by linarith)]
    norm_num
  rw [hq4]
  calc X ^ (65 * d) * log p ^ (8 * d + 3) ≤ X ^ (65 * d) * (X ^ (11 * d) * q) :=
        mul_le_mul_of_nonneg_left hLogPowLe (pow_nonneg hXNonneg _)
    _ = X ^ (65 * d) * X ^ (11 * d) * q := by ring
    _ ≤ X ^ (80 * d) * q := mul_le_mul_of_nonneg_right hXPowMulLe hqPos.le
    _ < q * q := mul_lt_mul_of_pos_right hXPowLtQ hqPos

end ArithmeticResults
