/- Reading edition
Combines elementary bounds in a large scale M with Λ at least the twentieth power of M to
verify two explicit bounds. The first bounds a scaled auxiliary quantity by Λ. The second
bounds an error ratio by one half.
-/

module

public import Mathlib

@[expose] public section

noncomputable section
namespace ZetaTheory.RealizationSystem.ScaleBudget2

theorem budget_bounds_of_scale {d supportBound firstScale3 secondScale3 e₁ e G Λ M S₀ auxBound S : ℝ} (hOneLeD : 1 ≤ d) (hdc : d ≤ supportBound) (hcM : supportBound ≤ M)
    (hR1 : 1 ≤ firstScale3) (hRLeM : firstScale3 ≤ M) (hB0 : 0 ≤ secondScale3) (hCardLeM : secondScale3 ≤ M) (he₁ : 0 < e₁) (hEOneLeOne : e₁ ≤ 1)
    (hOneLeEMCube : 1 ≤ e₁ * M ^ 3) (he : 0 < e) (he1 : e ≤ 1) (hSmallBound3 : 1 ≤ e * M) (hGNonneg : 0 ≤ G) (hGLeM : G ≤ M) (hM : 100 ≤ M)
    (hΛ : M ^ 20 ≤ Λ) (hSZeroDef : S₀ = d * (firstScale3 + 2))
    (hAuxDef : auxBound = d * secondScale3 + supportBound * d * S₀ * Real.log (2 * S₀ / e₁)) (hS : S = 2 * S₀ + G + 2 * e) :
    d * (8 * S₀ * d ^ 3 * auxBound) / e ^ 3 ≤ Λ ∧
      d * (auxBound + G + supportBound * S * (2 * S / e)) / (e ^ 2 / (8 * S) * Λ) ≤ 1 / 2 := by
  have hM1 : 1 ≤ M := by linarith
  have hMPos : 0 < M := by linarith
  have hDNonneg : 0 ≤ d := by linarith
  have hDLeM : d ≤ M := hdc.trans hcM
  have hc0 : 0 ≤ supportBound := by linarith
  have hSZeroPos : 0 < S₀ := by rw [hSZeroDef]; positivity
  have hS0Le2 : S₀ ≤ 3 * M ^ 2 := by rw [hSZeroDef]; nlinarith
  have hInvE1Le : e₁⁻¹ ≤ M ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ he₁]; linarith [mul_comm e₁ (M ^ 3)]
  have hInvELeM : e⁻¹ ≤ M := by
    rw [inv_eq_one_div, div_le_iff₀ he]; linarith [mul_comm e M]
  have hInvENonneg : 0 ≤ e⁻¹ := inv_nonneg.2 he.le
  have hRatioPos : 0 < 2 * S₀ / e₁ := by positivity
  have hLogRatioNonneg : 0 ≤ Real.log (2 * S₀ / e₁) := Real.log_nonneg (by rw [le_div_iff₀ he₁]; nlinarith)
  have hq : 2 * S₀ / e₁ ≤ 6 * M ^ 5 := by
    rw [div_eq_mul_inv]
    calc 2 * S₀ * e₁⁻¹ ≤ (2 * (3 * M ^ 2)) * M ^ 3 :=
          mul_le_mul (by linarith) hInvE1Le (inv_nonneg.2 he₁.le) (by positivity)
      _ = 6 * M ^ 5 := by ring
  have hLogRatioBound : Real.log (2 * S₀ / e₁) ≤ 6 * M ^ 5 := by
    have := Real.log_le_sub_one_of_pos hRatioPos; linarith
  have hAuxNonneg : 0 ≤ auxBound := by rw [hAuxDef]; positivity
  have hHeightLe9 : auxBound ≤ 19 * M ^ 9 := by
    rw [hAuxDef]
    have h1 : d * secondScale3 ≤ M * M := mul_le_mul hDLeM hCardLeM hB0 hMPos.le
    have h2 : supportBound * d * S₀ * Real.log (2 * S₀ / e₁) ≤ M * M * (3 * M ^ 2) * (6 * M ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hcM hDLeM hDNonneg hMPos.le) hS0Le2 hSZeroPos.le (by positivity)) hLogRatioBound hLogRatioNonneg
        (by positivity)
    have h3 : M * M ≤ M ^ 9 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : M * M * (3 * M ^ 2) * (6 * M ^ 5) = 18 * M ^ 9 := by ring
    linarith
  constructor
  · have hnum : d * (8 * S₀ * d ^ 3 * auxBound) ≤ M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9)) :=
      mul_le_mul hDLeM (mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ hDNonneg hDLeM 3) (by positivity)
        (by positivity)) hHeightLe9 hAuxNonneg (by positivity)) (by positivity) hMPos.le
    have hMSqLarge : (456 : ℝ) ≤ M ^ 2 := by nlinarith
    calc d * (8 * S₀ * d ^ 3 * auxBound) / e ^ 3 = d * (8 * S₀ * d ^ 3 * auxBound) * e⁻¹ ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9))) * M ^ 3 :=
          mul_le_mul hnum (pow_le_pow_left₀ hInvENonneg hInvELeM 3) (by positivity) (by positivity)
      _ = 456 * M ^ 18 := by ring
      _ ≤ M ^ 2 * M ^ 18 := mul_le_mul_of_nonneg_right hMSqLarge (by positivity)
      _ = M ^ 20 := by ring
      _ ≤ Λ := hΛ
  · have hMLeSq : M ≤ M ^ 2 := by nlinarith
    have hSM : S ≤ 8 * M ^ 2 :=     by rw [hS]; linarith
    have hS0 : 0 < S := by rw [hS]; positivity
    have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    have hRatioLeCube : 2 * S / e ≤ 16 * M ^ 3 := by
      rw [div_eq_mul_inv]
      calc 2 * S * e⁻¹ ≤ (2 * (8    * M ^ 2)) * M := mul_le_mul (by linarith) hInvELeM hInvENonneg (by positivity)
        _ = 16 * M ^ 3 := by ring
    have hRatioNonneg6 : 0 ≤ 2 * S / e := by positivity
    have hScaledRatioBound : supportBound * S * (2 * S / e) ≤ M * (8 * M ^ 2) * (16 * M ^ 3) :=
      mul_le_mul (mul_le_mul hcM    hSM hS0.le hMPos.le) hRatioLeCube hRatioNonneg6 (by positivity)
    have hGLeMNinth : G ≤ M ^ 9 := hGLeM.trans (le_self_pow₀ hM1 (by norm_num))
    have hSixthLeNinth : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have hTotalLeScaledNinth : auxBound + G + supportBound * S * (2 * S / e) ≤ 148 * M ^ 9 := by nlinarith
    have hTotalNonneg : 0 ≤ auxBound + G + supportBound * S * (2 * S / e) := by positivity
    have hA : d * (auxBound + G + supportBound * S * (2 * S / e)) ≤ M * (148 * M ^ 9) := mul_le_mul hDLeM hTotalLeScaledNinth hTotalNonneg hMPos.le
    have hSixthLower : (2 * 9472 : ℝ) ≤ M ^ 6 := by
      have : (100 : ℝ) ^ 6 ≤ M ^    6 := pow_le_pow_left₀ (by norm_num) hM 6
      linarith
    have key : d * (auxBound + G + supportBound * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2 ≤ Λ / 2 := by
      calc d * (auxBound + G + supportBound * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2
          ≤ (M * (148 * M ^ 9))     * (8 * (8 * M ^ 2)) * M ^ 2 :=
            mul_le_mul (mul_le_mul  hA (by linarith) (by positivity) (by positivity))
              (pow_le_pow_left₀     hInvENonneg hInvELeM 2) (by positivity) (by positivity)
        _ = 9472 * M ^ 14 := by     ring
        _ ≤ M ^ 6 * M ^ 14 / 2 :=   by
          have := mul_le_mul_of_nonneg_right hSixthLower (pow_pos hMPos 14).le
          linarith
        _ = M ^ 20 / 2 := by ring
        _ ≤ Λ / 2 := by linarith
    have hENeZero : e ≠ 0 := he.ne'
    have hSNeZero : S ≠ 0 := hS0.ne'
    rw [div_le_iff₀ (by positivity)]
    have hk : 0 ≤ e ^ 2 / (8 * S)   := by positivity
    generalize d * (auxBound + G + supportBound * S * (2 * S / e)) = A at key ⊢
    have hARescale : A = A * (8 * S) * e⁻¹ ^ 2 * (e ^ 2 / (8 * S)) := by
      field_simp
    calc A = A * (8 * S) * e⁻¹ ^    2 * (e ^ 2 / (8 * S)) := hARescale
      _ ≤ (Λ / 2) * (e ^ 2 / (8     * S)) := mul_le_mul_of_nonneg_right key hk
      _ = 1 / 2 * (e ^ 2 / (8 *     S) * Λ) := by ring

end ZetaTheory.RealizationSystem.ScaleBudget2
