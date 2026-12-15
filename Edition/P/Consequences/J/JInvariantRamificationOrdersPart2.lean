/- Reading edition
Proves that the j-invariant minus its value at τ0 vanishes to order 3 at j = 0, order 2 at
j = 1728 and order 1 otherwise, using analyticity of E4, E6 and Δ.
-/

module
public import P.Consequences.D.DerivativesOfJAndEisensteinSeriesPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma analyticAt_E4 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₄ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₄)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analyticAt_E6 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.E₆ (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo ModularForm.E₆)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analyticAt_discriminant (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => ModularForm.discriminant (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo CuspForm.discriminant)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

private lemma analyticOrderAt_sub_eq_one {g : ℂ → ℂ} {x c : ℂ} (hg : AnalyticAt ℂ g x)
    (hd : HasDerivAt g c x) (hc : c ≠ 0) : analyticOrderAt (fun z => g z - g x) x = 1 :=
  hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd.deriv ▸ hc)

theorem j_ramification_order : jRamificationOrder := by
  intro τ₀
  have hΔ : ModularForm.discriminant τ₀ ≠ 0 := ModularForm.discriminant_ne_zero τ₀
  have hInvDisc := (analyticAt_discriminant τ₀).inv (ModularForm.discriminant_ne_zero _)
  have hinv :
      analyticOrderAt (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ (τ₀ : ℂ) = 0 :=
    hInvDisc.analyticOrderAt_eq_zero.2 (by simp [ModularForm.discriminant_ne_zero])
  split_ifs with h0 h1
  · have hE4Zero : ModularForm.E₄ τ₀ = 0 := by
      simpa [modularJ, hΔ] using h0
    have hEBound16 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h6
      apply hΔ
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, hE4Zero, h6]
      ring
    have hFactor57 : (fun z : ℂ => modularJ (ofComplex z) - modularJ τ₀) =
        (fun z : ℂ => ModularForm.E₄ (ofComplex z)) ^ 3 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h0]
      simp only [sub_zero, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, modularJ, div_eq_mul_inv]
    have h4 : analyticOrderAt (fun z : ℂ => ModularForm.E₄ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analyticOrderAt_sub_eq_one (analyticAt_E4 τ₀) (hasDerivAt_E4_of_zero hE4Zero)
        (by simp [hEBound16, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, hE4Zero] using this
    rw [hFactor57, analyticOrderAt_mul ((analyticAt_E4 τ₀).pow 3) hInvDisc,
      analyticOrderAt_pow (analyticAt_E4 τ₀), h4, hinv]
    norm_num
  · have hE4Zero : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modularJ, h])
    have hEBound16 : ModularForm.E₆ τ₀ = 0 := by
      have h := j_sub_1728_eq τ₀
      rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (h.resolve_right hΔ)
    have hFactor57 : (fun z : ℂ => modularJ (ofComplex z) - modularJ τ₀) =
        (fun z : ℂ => ModularForm.E₆ (ofComplex z)) ^ 2 *
          (fun z : ℂ => ModularForm.discriminant (ofComplex z))⁻¹ := by
      funext z
      rw [h1, j_sub_1728_eq]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, div_eq_mul_inv]
    have h6 : analyticOrderAt (fun z : ℂ => ModularForm.E₆ (ofComplex z)) (τ₀ : ℂ) = 1 := by
      have := analyticOrderAt_sub_eq_one (analyticAt_E6 τ₀) (hasDerivAt_E6_of_zero hEBound16)
        (by simp [hE4Zero, Real.pi_ne_zero, Complex.I_ne_zero])
      simpa [ofComplex_apply, hEBound16] using this
    rw [hFactor57, analyticOrderAt_mul ((analyticAt_E6 τ₀).pow 2) hInvDisc,
      analyticOrderAt_pow (analyticAt_E6 τ₀), h6, hinv]
    norm_num
  · have hE4Zero : ModularForm.E₄ τ₀ ≠ 0 := fun h => h0 (by simp [modularJ, h])
    have hEBound16 : ModularForm.E₆ τ₀ ≠ 0 := by
      intro h
      apply h1
      have h' := j_sub_1728_eq τ₀
      rw [h] at h'
      simpa [sub_eq_zero] using h'
    have hj : AnalyticAt ℂ (fun z : ℂ => modularJ (ofComplex z)) τ₀ :=
      ((analyticAt_E4 τ₀).pow 3).div (analyticAt_discriminant τ₀)
        (ModularForm.discriminant_ne_zero _)
    have := analyticOrderAt_sub_eq_one hj (hasDerivAt_j τ₀)
      (by simp [hE4Zero, hEBound16, hΔ, Real.pi_ne_zero, Complex.I_ne_zero])
    simpa [ofComplex_apply] using this

end ArithmeticResults
