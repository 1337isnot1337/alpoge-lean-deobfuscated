/- Reading edition
Shows that a logarithmic upper bound on t forces c times the γth power of d plus t to lie
below p beyond a specified threshold.
-/

module
public import P.Consequences.C.ConditionalLargePrimeCurveStatementsPart3
public import P.Consequences.L.LogPowerVersusEighthRootPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem polynomial_lt_of_log_height_bound {c γ d : ℕ} (hd : 1 ≤ d) {κ a t : ℝ} (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (ha : 0 ≤ a) (ht : 0 ≤ t) {p : ℕ} (hp : largePrimeThreshold3 c γ d κ a < p)
    (hH : t + 1 ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6)) : (c : ℝ) * (d + t) ^ γ < p := by
  unfold largePrimeThreshold3 at hp
  have hEta : 0 < 1 - 5 * κ / 6 := by linarith
  set η : ℝ := 1 - 5 * κ / 6 with hη
  set Y : ℝ := (1 + a) / η with hY
  have hYBound : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hEta]
    linarith
  have hBasicBound : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hGamma : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set B : ℝ := d * (γ + 1) * (1 + a) / η with hB
  have hBDef2 : B = d * (γ + 1) * Y := by rw [hB, hY]; ring
  have hB1 : 1 ≤ B := by
    rw [hBDef2]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hBasicBound (by linarith)) hYBound
  set Z : ℝ := 10 ^ 50 * (c + 1) * B ^ 2 with hDataZ
  have hp' : Z ^ (8 * (γ + 1)) < p := hp
  clear_value η Y B Z
  have hBLe2 : B ≤ (c + 1) * B ^ 2 := by
    nlinarith [mul_nonneg hc0 (sq_nonneg B), mul_nonneg (by linarith : (0 : ℝ) ≤ B)
      (by linarith : (0 : ℝ) ≤ B - 1)]
  have hZBound8 : 10 ^ 50 * B ≤ Z := by
    rw [hDataZ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hBLe2 (by norm_num)
  have hOneLeZ : 1 ≤ Z := by nlinarith
  have hCardAux8 : (c : ℝ) ≤ Z := by
    have h1 : 1 ≤ 10 ^ 50 * B ^ 2 := by nlinarith
    calc (c : ℝ) ≤ (c + 1) * 1 := by linarith
      _ ≤ (c + 1) * (10 ^ 50 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z := by rw [hDataZ]; ring
  have hZPow : Z ≤ Z ^ (8 * (γ + 1)) := le_self_pow₀ hOneLeZ (by omega)
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have h3 : (3 : ℝ) ≤ 10 ^ 50 * B := by nlinarith
    linarith [Real.exp_one_lt_d9]
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have hqLower : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have hqPos2 : 0 < q := by linarith
  have hEightBound : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  clear_value q
  have hLowerBound12 : Z ^ (γ + 1) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 hqPos2.le ?_
    rw [hEightBound, ← pow_mul, mul_comm]
    exact hp'
  have hlog := log_pow_le_rpow_eighth hp1 γ
  rw [← hq] at hlog
  set L : ℝ := log p with hLDef
  clear_value L
  have ht' : t ≤ 200 * Y * L := by
    have h : 200 * (1 + a) * L / η = 200 * Y * L := by rw [hY]; ring
    linarith
  have hStepConclusion : 1 ≤ Y * L := one_le_mul_of_one_le_of_one_le hYBound hL
  have hdt : (d : ℝ) + t ≤ 201 * d * Y * L := by
    have h1 : (d : ℝ) ≤ d * (Y * L) := le_mul_of_one_le_right (by linarith) hStepConclusion
    have h2 : Y * L ≤ d * (Y * L) := le_mul_of_one_le_left (by linarith) hBasicBound
    nlinarith
  have hMBound : 0 ≤ 201 * d * Y := by positivity
  have hPowBound8 : ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdt γ
  have hMBound4 : 201 * d * Y * (8 * γ) ≤ Z := by
    have h : 201 * d * Y * (8 * γ) ≤ 1608 * B := by
      rw [hBDef2]
      have hYBound6 : 0 ≤ (d : ℝ) * Y := by positivity
      nlinarith
    have h' : 1608 * B ≤ 10 ^ 50 * B := by nlinarith
    linarith
  have hPowLe33 : (201 * d * Y) ^ γ * (8 * γ) ^ γ ≤ Z ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hMBound4 γ
  have hdt' : ((d : ℝ) + t) ^ γ ≤ Z ^ γ * q := by
    calc ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := hPowBound8
      _ ≤ (201 * d * Y) ^ γ * ((8 * γ) ^ γ * q) :=
          mul_le_mul_of_nonneg_left hlog (pow_nonneg hMBound _)
      _ = (201 * d * Y) ^ γ * (8 * γ) ^ γ * q := by ring
      _ ≤ Z ^ γ * q := mul_le_mul_of_nonneg_right hPowLe33 hqPos2.le
  have hqScale : q * q ≤ (p : ℝ) := by
    rw [← hEightBound, ← pow_two]
    exact pow_le_pow_right₀ hqLower (by norm_num)
  calc (c : ℝ) * (d + t) ^ γ ≤ c * (Z ^ γ * q) := mul_le_mul_of_nonneg_left hdt' hc0
    _ ≤ Z * (Z ^ γ * q) := mul_le_mul_of_nonneg_right hCardAux8 (by positivity)
    _ = Z ^ (γ + 1) * q := by ring
    _ < q * q := mul_lt_mul_of_pos_right hLowerBound12 hqPos2
    _ ≤ p := hqScale

end ArithmeticResults
