/- Reading edition
Derives, from a base scale and degree constraints, explicit ranges for the auxiliary
height, the derived small quantities, and the resulting perturbation parameter bounded by
a high power of the reciprocal scale.
-/

module
public import P.ZeroEstimates.S.ShortPrimeIntervalErrorEstimates

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ParameterChoices

theorem parameter_size_bounds2 {S t u c r : ℝ} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hOneLeD12 : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (hPLeYAddH : Y < P) (hRDef4 : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (hHDef7 : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hOneLeDReal : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD12
  have hdNeZero : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have hSLePowThreeHundred : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have hOneLeK : (1 : ℝ) ≤ k := by linarith
  have hOneLeT : 1 ≤ t := by linarith
  have hOneLeKT : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le hOneLeK hOneLeT
  have hOneLeY : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hOneLeKT) hY
  have hSMulU : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have hSPowMulUPow : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, hSMulU, one_pow, mul_one]
  have hSuccEq : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    rw [pow_add, pow_one, mul_comm (u ^ b), ← mul_assoc, hSMulU, one_mul]
  have hPowAnti : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hc0 : 0 ≤ c := by linarith
  have hCLeS3 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hCSqLeS : c ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hc
  have hKtNonneg : (0 : ℝ) ≤ k * t := by linarith
  have hSPowLeKT : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]; exact mul_le_mul hk' ht' (by positivity) (by positivity)
  have hKtPowLeR : ((k : ℝ) * t) ^ 300 ≤ r := by
    have e : (((k : ℝ) * t) ^ 300) ^ d ≤ Y := by rw [← pow_mul]; exact hY
    rw [hRDef4]
    calc ((k : ℝ) * t) ^ 300 = ((((k : ℝ) * t) ^ 300) ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg hKtNonneg _) hdNeZero).symm
      _ ≤ (Y : ℝ) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (pow_nonneg hKtNonneg _) _) e (by positivity)
  have hRLeY : r ≤ Y := by
    rw [hRDef4]
    calc (Y : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeY (inv_le_one_of_one_le₀ hOneLeDReal)
      _ = Y := Real.rpow_one _
  have hrd : r ^ d = Y := by rw [hRDef4]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hdNeZero
  have hr0 : 0 ≤ r := by rw [hRDef4]; positivity
  have hrk : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hOneLeT) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) hSPowLeKT 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ r := hKtPowLeR
  have hKLeFourthPow : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hOneLeK (by norm_num)
  have hOneLeKFourth : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hOneLeK
  have hSLePowThousand : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have hSPowThousandLeR : S ^ 1000 ≤ r := le_trans (le_mul_of_one_le_left (by positivity) hOneLeKFourth) hrk
  have hSPowThousandLeY : S ^ 1000 ≤ Y := hSPowThousandLeR.trans hRLeY
  have hYPos : (0 : ℝ) < Y := by linarith
  have hHundredKLeY : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul hKLeFourthPow (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := hSPowMulUPow 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ r * u ^ 200 := mul_le_mul_of_nonneg_right hrk (pow_nonneg hu0.le 200)
  have hHundredLeSPow : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have hKFourthMulHundredLe : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left hHundredLeSPow (by positivity)
  have hHundredLeRUPow : (100 : ℝ) ≤ r * u ^ 200 := by linarith
  have hH : (H : ℝ) ≤ r * u ^ 200 := by
    rw [hHDef7]; exact Nat.floor_le (mul_nonneg hr0 (pow_nonneg hu0.le _))
  have hRUPowLtHAddOne : r * u ^ 200 < (H : ℝ) + 1 := by rw [hHDef7]; exact Nat.lt_floor_add_one _
  have hOneLeHReal : (1 : ℝ) ≤ H := by linarith
  have hKPowSPowLeTwiceH : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H := by linarith
  have hHPowLeYUPow : (H : ℝ) ^ d ≤ Y * u ^ 200 :=
    calc (H : ℝ) ^ d ≤ (r * u ^ 200) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hH d
      _ = r ^ d * u ^ (200 * d) := by rw [mul_pow, ← pow_mul]
      _ = Y * u ^ (200 * d) := by rw [hrd]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_left (hPowAnti 200 (200 * d) (by omega)) hYPos.le
  have hUPowLeHundredth : u ^ 200 ≤ 1 / 100 := by
    have := hPowAnti 1 200 (by norm_num); rw [pow_one] at this; linarith
  have hOneLeH2 : 1 ≤ H := by exact_mod_cast hOneLeHReal
  have hKLeH : k ≤ H := by rw [hHDef7]; apply Nat.le_floor; linarith
  have hTwiceHPowAddKSuccLeP : 2 * H ^ d + k + 1 ≤ P := by
    have hYSuccLeP : Y + 1 ≤ P := hPLeYAddH
    have hYSuccLePCast : (Y : ℝ) + 1 ≤ P := by exact_mod_cast hYSuccLeP
    have e1 := mul_le_mul_of_nonneg_left hUPowLeHundredth hYPos.le
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have hThreeCSqHLeR : 3 * c ^ 2 * (H : ℝ) ≤ r := by
    have e1 : c ^ 2 * (H : ℝ) ≤ S * (r * u ^ 200) := mul_le_mul hCSqLeS hH (Nat.cast_nonneg _) hS0.le
    have e : S * u ^ 200 = u ^ 199 := hSuccEq 199
    have e2 : S * (r * u ^ 200) = r * u ^ 199 := by rw [← e]; ring
    have hExpEqPow2 : u ^ 199 ≤ 1 / 100 := by
      have := hPowAnti 1 199 (by norm_num); rw [pow_one] at this; linarith
    have hMulBound30 := mul_le_mul_of_nonneg_left hExpEqPow2 hr0
    linarith
  have hTwoCRLeYSq : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    have hTwoSLeSSq : 2 * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have hS2 : S ^ 2 ≤ S ^ 1000 := pow_le_pow_right₀ hS1 (by norm_num)
    have hTwoCLeY : 2 * c ≤ Y := by linarith
    calc 2 * c * r ≤ (Y : ℝ) * Y := mul_le_mul hTwoCLeY hRLeY hr0 hYPos.le
      _ = (Y : ℝ) ^ 2 := (sq _).symm
  have hTwoCCubedHPowLtP : (2 * c ^ 3 * (H : ℝ)) ^ d < P := by
    have hc3 : c ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hc
    have e0 : 0 ≤ 2 * c ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc0 3)
    have e1 : 2 * c ^ 3 * (H : ℝ) ≤ 2 * c ^ 3 * (r * u ^ 200) := mul_le_mul_of_nonneg_left hH e0
    have e2 : 2 * c ^ 3 * (r * u ^ 200) = 2 * c ^ 3 * u ^ 200 * r := by ring
    have e : S * u ^ 200 = u ^ 199 := hSuccEq 199
    have hExpEqPow2 : 2 * c ^ 3 * u ^ 200 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0.le 200)
      have := hPowAnti 1 199 (by norm_num); rw [pow_one] at this; linarith
    have hMulBound30 : 0 ≤ 2 * c ^ 3 * u ^ 200 := mul_nonneg e0 (pow_nonneg hu0.le _)
    calc (2 * c ^ 3 * (H : ℝ)) ^ d ≤ (2 * c ^ 3 * u ^ 200 * r) ^ d :=
          pow_le_pow_left₀ (mul_nonneg e0 (Nat.cast_nonneg _)) (e1.trans e2.le) d
      _ = (2 * c ^ 3 * u ^ 200) ^ d * r ^ d := mul_pow _ _ _
      _ ≤ 1 * r ^ d := mul_le_mul_of_nonneg_right (pow_le_one₀ hMulBound30 hExpEqPow2) (pow_nonneg hr0 _)
      _ = Y := by rw [one_mul, hrd]
      _ < P := by exact_mod_cast hPLeYAddH
  exact ⟨⟨hOneLeH2, hKLeH, hTwiceHPowAddKSuccLeP, hThreeCSqHLeR, hTwoCCubedHPowLtP, hTwoCRLeYSq⟩, hOneLeHReal, hKPowSPowLeTwiceH, by linarith, hr0, hSPowThousandLeY⟩

theorem perturbation_param_bounds {S u c τ η x₀ x₁ l : ℝ} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (hXZeroNonneg : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (hPowerLowerBound : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (hTauDef5 : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  have hS0 : 0 < S := by linarith
  have hSMulU : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, hSMulU, one_pow, one_mul]
  have hSuccEq : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have hPowAnti : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hPowAddDecay : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have hCLeS3 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have hCSeventhLeS : c ^ 7 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 10)).trans hc
  have hDLeS : (d : ℝ) ≤ S := hd.trans hCLeS3
  have hScaledUPowAddXNonneg : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 7)) (pow_nonneg hu0.le 200)) hPowerLowerBound
  have hTauNonneg : 0 ≤ τ := by
    rw [hTauDef5]; exact add_nonneg (by linarith) (mul_nonneg (by positivity) hScaledUPowAddXNonneg)
  have hτ : τ ≤ 40 * u ^ 198 := by
    rw [hTauDef5]
    have e1 : c ^ 7 * u ^ 200 ≤ S * u ^ 200 := mul_le_mul_of_nonneg_right hCSeventhLeS (pow_nonneg hu0.le _)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have h4 := mul_le_mul (show 4 * (d : ℝ) ≤ 4 * S by linarith) hX hScaledUPowAddXNonneg (by linarith)
    have e2 : 4 * S * (8 * S * u ^ 200 + u ^ 1000) = 32 * (S ^ 2 * u ^ 200) + 4 * (S * u ^ 1000) := by
      ring
    have hExpEqPow2 : S ^ 2 * u ^ 200 = u ^ 198 := key 2 198
    have hMulBound30 : S * u ^ 1000 = u ^ 999 := hSuccEq 999
    have hPowEq17 := hPowAnti 198 999 (by norm_num)
    have hPowEq14 := hPowAnti 198 1000 (by norm_num)
    linarith
  have hTauLeUPow196 : τ ≤ u ^ 196 := by
    have e : u ^ 198 ≤ u ^ 196 * (1 / 100) ^ 2 := hPowAddDecay 196 2; have := pow_pos hu0 196
    linarith
  have hTauLeUPow190 : τ ≤ u ^ 190 := by
    have e : u ^ 198 ≤ u ^ 190 * (1 / 100) ^ 8 := hPowAddDecay 190 8; have := pow_pos hu0 190
    linarith
  have hrp : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hTauNonneg hTauLeUPow196 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  refine ⟨hTauNonneg, hTauLeUPow190, ?_⟩
  rw [eη]
  have hs : Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2)) ≤ 2 * u ^ 73 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
    have e1 : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) :=
      calc _ ≤ τ * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) hTauNonneg
        _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right hTauLeUPow196 (by linarith)
    have e2 : S * u ^ 196 = u ^ 195 := hSuccEq 195
    have hExpEqPow2 := hPowAnti 148 195 (by norm_num)
    have hMulBound30 := hPowAnti 148 196 (by norm_num)
    have hPowEq17 : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := hPowAddDecay 147 1
    have hPowEq14 := hPowAnti 146 147 (by norm_num)
    have hTwiceUPowSq : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
    rw [hTwiceUPowSq]
    linarith
  linarith

end ZeroEstimates.Field.Quantitative2.ParameterChoices
