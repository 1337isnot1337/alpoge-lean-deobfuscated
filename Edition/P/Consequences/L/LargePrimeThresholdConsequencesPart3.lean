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
  have hEtaPos : 0 < η := by rw [hEtaDef2]; linarith
  have hEtaLe : η ≤ 1 / 6 := by rw [hEtaDef2]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ hEtaPos]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcR : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
  have hGammaOne : (1 : ℝ) ≤ (γ : ℝ) + 1 := by have := (Nat.cast_nonneg γ : (0 : ℝ) ≤ γ); linarith
  set W : ℝ := (d : ℝ) * ((γ : ℝ) + 1) * (1 + a) / η with hWDef2
  set Y : ℝ := (1 + a) / η with hYDef10
  have hInvLeY : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) hEtaPos.le
  have hYOne : 1 ≤ Y := by linarith
  have hWEq : W = (d : ℝ) * ((γ : ℝ) + 1) * Y := by rw [hWDef2, hYDef10]; ring
  have hDLe : (d : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := le_mul_of_one_le_right (by linarith) hGammaOne
  have hOneLeProd : (1 : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := hdR.trans hDLe
  have hDLeW : (d : ℝ) ≤ W := by
    rw [hWEq]
    exact hDLe.trans (le_mul_of_one_le_right (by linarith) hYOne)
  have hWY : Y ≤ W := by
    rw [hWEq]
    exact le_mul_of_one_le_left (by linarith) hOneLeProd
  have hWOne : (1 : ℝ) ≤ W := hdR.trans hDLeW
  have hWLeSq : W ≤ W ^ 2 := le_self_pow₀ hWOne (by norm_num)
  set X : ℝ := 10 ^ 50 * ((c : ℝ) + 1) * W ^ 2 with hXDef2
  have hXGe : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * 1 * (d : ℝ) := by ring
      _ ≤ X := by rw [hXDef2]; gcongr; exact hDLeW.trans hWLeSq
  have hXGeEta : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [hXDef2]; gcongr; exact hInvLeY.trans hWY
  clear_value X W Y
  have hX1 : 1 ≤ X := by linarith
  have hXLtP : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega : 8 * (γ + 1) ≠ 0)) hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ((144 * 480 * d + 1 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h
  · have h : ((1000 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h.le
  · have hM : (⌈8 / η⌉₊ : ℝ) < 8 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have hEtaIneq : 8 / η + 1 ≤ 9 * (1 / η) := by
      have : 8 / η = 8 * (1 / η) := by ring
      rw [this]; linarith
    have hM2 : ((⌈8 / η⌉₊ ^ 2 : ℕ) : ℝ) < p := by
      push_cast
      calc (⌈8 / η⌉₊ : ℝ) ^ 2 ≤ (9 * (1 / η)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hM.le.trans hEtaIneq) 2
        _ = 81 * (1 / η) ^ 2 := by ring
        _ ≤ 10 ^ 50 * (1 / η) ^ 2 := by gcongr; norm_num
        _ ≤ X := hXGeEta
        _ < p := hXLtP
    exact_mod_cast hM2.le
  · set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hqDef
    have hXPowLeP : X ^ (8 : ℝ) ≤ p := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact le_trans (pow_le_pow_right₀ hX1 (by omega : 8 ≤ 8 * (γ + 1))) hp.le
    have hq : X ≤ q := by
      calc X = (X ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← rpow_mul (by linarith)]; norm_num
        _ ≤ q := rpow_le_rpow (by positivity) hXPowLeP (by norm_num)
    have hQOne : 1 ≤ q := hX1.trans hq
    have hPRootEq : (p : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
      rw [hqDef, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have hQCube : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = q := by
      rw [hqDef, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have hLogLe : log p ≤ (p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) :=
      log_le_rpow_div (by positivity) (by norm_num)
    have hLogCube : log p ^ 3 ≤ 24 ^ 3 * q := by
      calc log p ^ 3 ≤ ((p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24)) ^ 3 :=
            pow_le_pow_left₀ (log_nonneg hp1) hLogLe 3
        _ = 24 ^ 3 * q := by rw [div_pow, hQCube]; ring
    have hEtaQ : 10 ^ 50 ≤ η * q := by
      calc (10 : ℝ) ^ 50 ≤ 10 ^ 50 * (1 / η) := by linarith
        _ = η * (10 ^ 50 * (1 / η) ^ 2) := by field_simp
        _ ≤ η * X := mul_le_mul_of_nonneg_left hXGeEta hEtaPos.le
        _ ≤ η * q := mul_le_mul_of_nonneg_left hq hEtaPos.le
    rw [hPRootEq]
    calc 10 ^ 40 * (log p ^ 3 + 1) ≤ 10 ^ 40 * (24 ^ 3 * q + q) := by linarith
      _ ≤ 10 ^ 50 * q := by linarith
      _ ≤ η * q * q := mul_le_mul_of_nonneg_right hEtaQ (by linarith)
      _ = η * q ^ 2 := by ring

end ArithmeticResults
