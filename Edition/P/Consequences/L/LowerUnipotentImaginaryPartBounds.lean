/- Reading edition
Computes the lower unipotent action on the upper half-plane and bounds its imaginary part
below when the denominator’s imaginary component dominates.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane

theorem coe_lower_unipotent_smul (M : ℕ) (τ : ℍ) :
    ((lowerUnipotent3 M • τ : ℍ) : ℂ) = τ / ((M : ℂ) * τ + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [lowerUnipotent3]

theorem mul_im_le_norm_denom (M : ℕ) (τ : ℍ) : (M : ℝ) * τ.im ≤ ‖(M : ℂ) * τ + 1‖ := by
  have h := Complex.abs_im_le_norm ((M : ℂ) * τ + 1)
  have hMapAux4 : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [hMapAux4, abs_of_nonneg (by positivity)] at h
  exact h

private theorem im_smul_eq (M : ℕ) (τ : ℍ) :
    (lowerUnipotent3 M • τ : ℍ).im = τ.im / Complex.normSq ((M : ℂ) * τ + 1) := by
  rw [← UpperHalfPlane.coe_im, coe_lower_unipotent_smul, Complex.div_im]
  have hTailBound : ((M : ℂ) * τ + 1).re = (M : ℝ) * τ.re + 1 := by simp
  have hMapAux4 : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [hTailBound, hMapAux4, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

theorem lower_bound_im_lower_unipotent_smul (M : ℕ) (hM : 1 ≤ M) (τ : ℍ)
    (h : |(M : ℝ) * τ.re + 1| ≤ M * τ.im) :
    1 / (2 * (M : ℝ) ^ 2 * τ.im) ≤ (lowerUnipotent3 M • τ : ℍ).im := by
  have hy : 0 < τ.im := τ.im_pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : Complex.normSq ((M : ℂ) * τ + 1) = ((M : ℝ) * τ.re + 1) ^ 2 + ((M : ℝ) * τ.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hsq : ((M : ℝ) * τ.re + 1) ^ 2 ≤ ((M : ℝ) * τ.im) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpos : 0 < Complex.normSq ((M : ℂ) * τ + 1) := by
    rw [hN]
    have : 0 < ((M : ℝ) * τ.im) ^ 2 := by positivity
    positivity
  rw [im_smul_eq, div_le_div_iff₀ (by positivity) hpos, hN]
  nlinarith

end ArithmeticResults
