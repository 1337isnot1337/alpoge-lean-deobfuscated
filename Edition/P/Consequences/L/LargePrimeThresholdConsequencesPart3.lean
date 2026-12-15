/- Reading edition
Shows that a prime exceeding an explicit threshold depending on parameters satisfies
several size conditions, including p ≥ 1000 and a polylogarithmic bound against p^(1/4).
-/

module
public import P.Consequences.C.ConditionalLargePrimeCurveStatementsPart3
public import P.Consequences.L.LogPowerVersusEighthRootPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem large_prime_threshold_consequences {c γ d : ℕ} (hd : 1 ≤ d) {κ a : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (ha : 0 ≤ a) {p : ℕ} (hp : largePrimeThreshold3 c γ d κ a < p) :
    144 * 480 * d + 1 < p ∧ 1000 ≤ p ∧ ⌈8 / (1 - 5 * κ / 6)⌉₊ ^ 2 ≤ p ∧
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
  unfold largePrimeThreshold3 at hp
  set η : ℝ := 1 - 5 * κ / 6 with hEtaDef2
  have hEta : 0 < η := by rw [hEtaDef2]; linarith
  have hEtaLe : η ≤ 1 / 6 := by rw [hEtaDef2]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ hEta]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcR : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
  have hGBound4 : (1 : ℝ) ≤ (γ : ℝ) + 1 := by have := (Nat.cast_nonneg γ : (0 : ℝ) ≤ γ); linarith
  set W : ℝ := (d : ℝ) * ((γ : ℝ) + 1) * (1 + a) / η with hWDef2
  set Y : ℝ := (1 + a) / η with hY6
  have hYDivEta : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) hEta.le
  have hYBound : 1 ≤ Y := by linarith
  have hWEq10 : W = (d : ℝ) * ((γ : ℝ) + 1) * Y := by rw [hWDef2, hY6]; ring
  have hDLeG : (d : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := le_mul_of_one_le_right (by linarith) hGBound4
  have hOneLeFactor4 : (1 : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := hdR.trans hDLeG
  have hDense : (d : ℝ) ≤ W := by
    rw [hWEq10]
    exact hDLeG.trans (le_mul_of_one_le_right (by linarith) hYBound)
  have hWY : Y ≤ W := by
    rw [hWEq10]
    exact le_mul_of_one_le_left (by linarith) hOneLeFactor4
  have hAux6 : (1 : ℝ) ≤ W := hdR.trans hDense
  have hEqAux2 : W ≤ W ^ 2 := le_self_pow₀ hAux6 (by norm_num)
  set X : ℝ := 10 ^ 50 * ((c : ℝ) + 1) * W ^ 2 with hXDef2
  have hdStep : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * 1 * (d : ℝ) := by ring
      _ ≤ X := by rw [hXDef2]; gcongr; exact hDense.trans hEqAux2
  have hXPowNonneg6 : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [hXDef2]; gcongr; exact hYDivEta.trans hWY
  clear_value X W Y
  have hX1 : 1 ≤ X := by linarith
  have hPowAux2 : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega : 8 * (γ + 1) ≠ 0)) hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ((144 * 480 * d + 1 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h
  · have h : ((1000 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h.le
  · have hM : (⌈8 / η⌉₊ : ℝ) < 8 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have hNineBound : 8 / η + 1 ≤ 9 * (1 / η) := by
      have : 8 / η = 8 * (1 / η) := by ring
      rw [this]; linarith
    have hM2 : ((⌈8 / η⌉₊ ^ 2 : ℕ) : ℝ) < p := by
      push_cast
      calc (⌈8 / η⌉₊ : ℝ) ^ 2 ≤ (9 * (1 / η)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hM.le.trans hNineBound) 2
        _ = 81 * (1 / η) ^ 2 := by ring
        _ ≤ 10 ^ 50 * (1 / η) ^ 2 := by gcongr; norm_num
        _ ≤ X := hXPowNonneg6
        _ < p := hPowAux2
    exact_mod_cast hM2.le
  · set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hqDef
    have hAuxBound : X ^ (8 : ℝ) ≤ p := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact le_trans (pow_le_pow_right₀ hX1 (by omega : 8 ≤ 8 * (γ + 1))) hp.le
    have hq : X ≤ q := by
      calc X = (X ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← rpow_mul (by linarith)]; norm_num
        _ ≤ q := rpow_le_rpow (by positivity) hAuxBound (by norm_num)
    have hqLower : 1 ≤ q := hX1.trans hq
    have hTwoLe7 : (p : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
      rw [hqDef, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have hIneq2 : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = q := by
      rw [hqDef, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have hlog : log p ≤ (p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) :=
      log_le_rpow_div (by positivity) (by norm_num)
    have hLogThree : log p ^ 3 ≤ 24 ^ 3 * q := by
      calc log p ^ 3 ≤ ((p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24)) ^ 3 :=
            pow_le_pow_left₀ (log_nonneg hp1) hlog 3
        _ = 24 ^ 3 * q := by rw [div_pow, hIneq2]; ring
    have hEtaMulLower2 : 10 ^ 50 ≤ η * q := by
      calc (10 : ℝ) ^ 50 ≤ 10 ^ 50 * (1 / η) := by linarith
        _ = η * (10 ^ 50 * (1 / η) ^ 2) := by field_simp
        _ ≤ η * X := mul_le_mul_of_nonneg_left hXPowNonneg6 hEta.le
        _ ≤ η * q := mul_le_mul_of_nonneg_left hq hEta.le
    rw [hTwoLe7]
    calc 10 ^ 40 * (log p ^ 3 + 1) ≤ 10 ^ 40 * (24 ^ 3 * q + q) := by linarith
      _ ≤ 10 ^ 50 * q := by linarith
      _ ≤ η * q * q := mul_le_mul_of_nonneg_right hEtaMulLower2 (by linarith)
      _ = η * q ^ 2 := by ring

end ArithmeticResults
