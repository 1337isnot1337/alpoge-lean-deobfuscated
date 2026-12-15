/- Reading edition
Proves two elementary real inequalities combining linear, square-root, and
multiplicatively scaled error terms into power bounds in two large parameters.
-/

module

public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem total_error_le_beta_div_T {β T betaBound scaleUpper e e₁ R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (hLowerBound17 : scaleUpper ≤ β * T ^ 2)
    (hMatrixScaleNonneg : 0 ≤ scaleUpper) (hActivityMulENonneg : 0 ≤ betaBound * e) (hNormMulLe : betaBound * e ≤ β / T ^ 10) (he₁ : 0 ≤ e₁) (hFirstErrorUpper : e₁ ≤ β / T ^ 10)
    (hk : T ^ 60 ≤ k) (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀)
    (hBaseRUpper : R₀ ≤ 3 * β * T ^ 6) (hOrdNonneg : 0 ≤ Ord) (hOrdUpper : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (3 * (e₁ + betaBound * e) + 2 * scaleUpper * T ^ 2 / k + 10) +
        √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have hTPos : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← hBDef] at hNormMulLe hFirstErrorUpper hq hq'
  have hBetaEq : β = B * T ^ 10 := by rw [hBDef, div_mul_cancel₀ _ hP.ne']
  clear hBDef
  subst hBetaEq
  have hBLarge : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ hOneLeT5 (by norm_num)) hBLarge)
  have hB0 : 0 < B := by linarith
  have hkPos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hqPos : (0 : ℝ) < q := by linarith
  have hqkPos : (0 : ℝ) < q * k := mul_pos hqPos hkPos
  have hE : e₁ + betaBound * e ≤ 2 * B := by linarith
  have hScaledDivLeB : scaleUpper * T ^ 2 / k ≤ B := by
    rw [div_le_iff₀ hkPos]
    calc scaleUpper * T ^ 2 ≤ (B * T ^ 10 * T ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_right hLowerBound17 (by positivity)
      _ = B * T ^ 14 := by ring
      _ ≤ B * T ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) hB0.le
      _ ≤ B * k := mul_le_mul_of_nonneg_left hk hB0.le
  have hOrdDivLe : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ hqkPos]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := hOrdUpper
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) hqPos.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := hBaseRUpper
      _ = 3 * (B * T ^ 16) := by ring
  have hOneLeBT : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hOneLeT5)
  have hqLe : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul hqLe hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) hOrdDivLe (div_nonneg hOrdNonneg hqkPos.le) (by linarith)
  have hTwentyBound : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have hProdNonneg : 0 ≤ B * (B * T ^ 16) := by positivity
  have hMainBound : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have hProdEq : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have hFourProdEq : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr hMainBound
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff hTPos.ne']
    ring
  have hBLeBTEight : B ≤ B * T ^ 8 := le_mul_of_one_le_right hB0.le (one_le_pow₀ hOneLeT5)
  have hHundredBTEight : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have hMulDivEq : 2 * scaleUpper * T ^ 2 / k = 2 * (scaleUpper * T ^ 2 / k) := by ring
  rw [hr, hMulDivEq]
  linarith

theorem scaled_error_le_beta_sq_T_pow {β T ρ err : ℝ} (hT : 100 ≤ T) (hρ : 0 ≤ ρ) (hRhoLeT3 : ρ ≤ T) (hLowDigitSum2 : 0 ≤ err)
    (hErrorBound9 : err ≤ β ^ 2 * T ^ 30) :
    (1 + 1 / (1 / T)) * (5 * (1 + ρ) * err) ≤ β ^ 2 * T ^ 40 := by
  have hOneLeT5 : 1 ≤ T := by linarith
  rw [one_div_one_div]
  have h1 : 5 * (1 + ρ) * err ≤ 5 * (1 + T) * (β ^ 2 * T ^ 30) :=
    mul_le_mul (by linarith) hErrorBound9 hLowDigitSum2 (by linarith)
  have h2 : (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hHundredLeTEight : 100 ≤ T ^ 8 := le_trans hT (le_self_pow₀ hOneLeT5 (by norm_num))
  have h3 : 5 * (1 + T) * (1 + T) ≤ T ^ 10 := by
    have hTSqMul : T ^ 2 * 100 ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left hHundredLeTEight (by positivity)
    have hTTenEq : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    rw [hTTenEq]
    nlinarith
  calc (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) := h2
    _ = (5 * (1 + T) * (1 + T)) * (β ^ 2 * T ^ 30) := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

end ZeroEstimates
