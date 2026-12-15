/- Reading edition
Identifies the real determinant of a complex linear map with its squared determinant norm
and derives change of variables for injective complex differentiable maps.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

theorem det_restrict_scalars_eq_norm_sq {n : ℕ} (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    (A.restrictScalars ℝ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)).det =
      Complex.normSq A.det := by
  have h := LinearMap.det_restrictScalars (R := ℝ) (S := ℂ) (A := Fin n → ℂ)
    (f := (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)))
  rw [Algebra.norm_complex_apply] at h
  exact h

theorem integral_image_complex_jacobian : ComplexChangeOfVariables := by
  intro n S T g hS hT hd
  have hf : ∀ w ∈ S, HasFDerivWithinAt T
      ((fderiv ℂ T w).restrictScalars ℝ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) S w :=
    fun w hw => ((hd w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
    hS hf hT g]
  refine MeasureTheory.setIntegral_congr_fun hS fun w _ => ?_
  simp only [det_restrict_scalars_eq_norm_sq, abs_of_nonneg (Complex.normSq_nonneg _), Complex.mul_conj,
    Complex.real_smul]

end ArithmeticCore.imports
