/- Reading edition
Bounds a combined linear and square root error by β/T using explicit growth assumptions on
β, the sample count, and the auxiliary parameters.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2.PerturbationTransfer

theorem scaled_sqrt_error_le_div {β T R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (hk : T ^ 60 ≤ k)
    (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀) (hRZeroLe : R₀ ≤ 3 * β * T ^ 6)
    (hOrdNonneg2 : 0 ≤ Ord) (hOrdLe4 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (β / T ^ 9) + √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have hTPos : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← hBDef] at hq hq'
  have hBetaEq : β = B * T ^ 10 := by rw [hBDef, div_mul_cancel₀ _ hP.ne']
  clear hBDef
  subst hBetaEq
  have hBLarge : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ hOneLeT (by norm_num)) hBLarge)
  have hB0 : 0 < B := by linarith
  have hkPos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hqPos : (0 : ℝ) < q := by linarith
  have hqkPos : (0 : ℝ) < q * k := mul_pos hqPos hkPos
  have hOrdDivLe : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ hqkPos]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := hOrdLe4
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) hqPos.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := hRZeroLe
      _ = 3 * (B * T ^ 16) := by ring
  have hOneLeBT : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hOneLeT)
  have hqLe : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul hqLe hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) hOrdDivLe (div_nonneg hOrdNonneg2 hqkPos.le) (by linarith)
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
  have hPowDivCancel : B * T ^ 10 / T ^ 9 = B * T := by
    rw [div_eq_iff (pow_pos hTPos 9).ne']
    ring
  have h1 : B * T ≤ B * T ^ 8 := by
    have : T ≤ T ^ 8 := le_self_pow₀ hOneLeT (by norm_num)
    exact mul_le_mul_of_nonneg_left this hB0.le
  have hHundredBTEight : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have hBTPowNonneg : 0 ≤ B * T ^ 8 := by positivity
  rw [hr, hPowDivCancel]
  linarith

end ZeroEstimates.Field.Quantitative2.PerturbationTransfer
