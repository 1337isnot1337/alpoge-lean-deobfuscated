/- Reading edition
Shows that integral matrix products and vector actions commute with scalar extension and
that unimodular matrices act bijectively on real vectors.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section

namespace TorsionPoints2.P.IntegralBasisChange
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma int_matrix_cast_mul {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : intMatrixCast4 R (a * b) = intMatrixCast4 R a * intMatrixCast4 R b := by
  ext i k; simp [intMatrixCast4, mul_apply]

lemma intMatrixCast_one4 {R : Type} [Ring R] : intMatrixCast4 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [intMatrixCast4, one_apply, h]

lemma complex_mul_vec_of_real (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (intMatrixCast4 ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((intMatrixCast4 ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, intMatrixCast4]

lemma complex_mul_vec_of_int (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (intMatrixCast4 ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, intMatrixCast4]

lemma of_real_int_matrix_mul (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (intMatrixCast4 ℝ a * b).map Complex.ofReal = intMatrixCast4 ℂ a * b.map Complex.ofReal := by
  ext i k; simp [intMatrixCast4, mul_apply]

lemma of_real_mul_int_matrix (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * intMatrixCast4 ℝ a).map Complex.ofReal = b.map Complex.ofReal * intMatrixCast4 ℂ a := by
  ext i k; simp [intMatrixCast4, mul_apply]

lemma unimodular_mul_vec_bijective (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => intMatrixCast4 ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => intMatrixCast4 ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← int_matrix_cast_mul, Units.inv_mul, intMatrixCast_one4, one_mulVec]
  · simp only [mulVec_mulVec, ← int_matrix_cast_mul, Units.mul_inv, intMatrixCast_one4, one_mulVec]

end TorsionPoints2.P.IntegralBasisChange

open TorsionPoints2.P.IntegralBasisChange Matrix in
theorem TorsionPoints2.P.right_independent_of_basis_change : TorsionPoints2.PeriodMatrixChangeOfBasis := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold TorsionPoints2.IsLatticePeriodMatrix at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * TorsionPoints2.intMatrixCast4 ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => TorsionPoints2.intMatrixCast4 ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, complex_mul_vec_of_real]
    rw [e]; exact hb.comp (unimodular_mul_vec_bijective γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, complex_mul_vec_of_int, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, complex_mul_vec_of_int]⟩
  · rw [Matrix.mul_assoc, ← of_real_int_matrix_mul, hc, of_real_mul_int_matrix, ← Matrix.mul_assoc, hj, Matrix.smul_mul]
