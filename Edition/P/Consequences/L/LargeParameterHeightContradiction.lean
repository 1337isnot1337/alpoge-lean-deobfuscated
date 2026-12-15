/- Reading edition
Combines a logarithmic height bound and a polynomial upper bound for p to contradict p
exceeding the six hundredth power of A.
-/

module
public import P.Consequences.L.LargeParameterLogarithmicBounds

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Real

theorem false_of_height_and_image_bounds {p A d h : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A) (hp : A ^ 600 < p)
    (hh : 0 ≤ h) (hbound : h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2)
    (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False := by
  obtain ⟨hPowLtP, hOneLeLog, hLogPBound, -⟩ := log_bounds_of_large_parameters hd hA hp
  have hp0 : 0 < p := lt_trans (by positivity) hPowLtP
  set q : ℝ := p ^ (1 / 1200 : ℝ) with hqDef
  have hqPos : 0 < q := rpow_pos_of_pos hp0 _
  have hqp : q ^ 1200 = p := by
    rw [hqDef, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have hqGtTenPowFifteen : (10 : ℝ) ^ 15 < q := by
    refine lt_of_pow_lt_pow_left₀ 1200 hqPos.le ?_
    rw [← pow_mul, hqp]
    exact hPowLtP
  have hd3Le7 : d ^ 3 ≤ d ^ 7 := pow_le_pow_right₀ hd (by norm_num)
  have hdLePow : d ≤ d ^ 7 := le_self_pow₀ hd (by norm_num)
  have hdPowSevenLeA : d ^ 7 ≤ A := by
    have h1 : 1 ≤ d ^ 7 := one_le_pow₀ hd
    nlinarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hd) hdPowSevenLeA
  have hASqLt : A ^ 2 < q ^ 4 := by
    refine lt_of_pow_lt_pow_left₀ 300 (by positivity) ?_
    calc (A ^ 2) ^ 300 = A ^ 600 := by ring
      _ < p := hp
      _ = q ^ 1200 := hqp.symm
      _ = (q ^ 4) ^ 300 := by ring
  have hLogNonneg : 0 ≤ log p := by linarith
  have hOneLeLogSq : 1 ≤ log p ^ 2 := one_le_pow₀ hOneLeLog
  have hdLe : d ≤ A ^ 2 * log p ^ 2 := by
    have hALeSq : A ≤ A ^ 2 := by nlinarith
    have hA2 : A ^ 2 ≤ A ^ 2 * log p ^ 2 := le_mul_of_one_le_right (by positivity) hOneLeLogSq
    linarith
  have hhBound : h ≤ 10 ^ 6 * (A ^ 2 * log p ^ 2) := by
    calc h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2 := hbound
      _ ≤ 10 ^ 6 * A * A * log p ^ 2 := by gcongr; linarith
      _ = 10 ^ 6 * (A ^ 2 * log p ^ 2) := by ring
  have hQSixBound : A ^ 2 * log p ^ 2 ≤ 1440000 * q ^ 6 := by
    calc A ^ 2 * log p ^ 2 ≤ q ^ 4 * (1200 * q) ^ 2 :=
          mul_le_mul hASqLt.le (pow_le_pow_left₀ hLogNonneg hLogPBound 2) (by positivity) (by positivity)
      _ = 1440000 * q ^ 6 := by ring
  have hX : d + h ≤ 10 ^ 13 * q ^ 6 := by
    have hqSixNonneg : 0 ≤ q ^ 6 := by positivity
    nlinarith
  have hPowMul : q ^ 480 * q ^ 720 ≤ (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by
    calc q ^ 480 * q ^ 720 = p := by rw [← pow_add, hqp]
      _ ≤ 10 ^ 700 * (d + h) ^ 120 := himage
      _ ≤ 10 ^ 700 * (10 ^ 13 * q ^ 6) ^ 120 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hX 120) (by positivity)
      _ = (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by rw [mul_pow, ← pow_mul q, mul_assoc]
  have hqPowUpper : q ^ 480 ≤ 10 ^ 700 * (10 ^ 13) ^ 120 :=
    le_of_mul_le_mul_right hPowMul (by positivity)
  have hPowLt : ((10 : ℝ) ^ 15) ^ 480 < q ^ 480 := pow_lt_pow_left₀ hqGtTenPowFifteen (by positivity) (by norm_num)
  have hcmp : (10 : ℝ) ^ 700 * (10 ^ 13) ^ 120 ≤ ((10 : ℝ) ^ 15) ^ 480 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact lt_irrefl _ ((hqPowUpper.trans hcmp).trans_lt hPowLt)

end ArithmeticResults.DegreeTheory
