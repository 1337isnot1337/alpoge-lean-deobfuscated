/- Reading edition
Shows that a non-scalar integer matrix fixing a point of ℍ can be conjugated by SL2(ℤ) so
its lower-left entry is nonzero and bounded by its determinant, giving negative
discriminant.
-/

module

public import P.AdditionalResults.M.ModularReductionWitnessPredicate
public import Mathlib.NumberTheory.Modular

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace ModularAction

private lemma affineCompatible_conj {A : Matrix (Fin 2) (Fin 2) ℤ} (g : SL(2, ℤ)) {τ : ℍ}
    (hτ : IsMobiusTransform A τ τ) :
    IsMobiusTransform ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (g • τ) (g • τ) := by
  obtain ⟨hDetAux4, heq⟩ := hτ
  refine ⟨by rwa [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one], ?_⟩
  have hg : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hSmulCompat := UpperHalfPlane.coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hSmulCompat
  have hD : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    intro hD
    have hMapAux4 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, hSmulCompat, hD, div_zero] at hMapAux4
    simp at hMapAux4
  rw [hSmulCompat, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  field_simp
  linear_combination ((g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0) ^ 2 * heq

private lemma lower_left_ne_zero_and_im_identity {B : Matrix (Fin 2) (Fin 2) ℤ} (hs : ∀ s : ℤ, B ≠ s • 1)
    {z : ℍ} (h : (B 0 0 : ℂ) * z + B 0 1 = (B 1 0 * z + B 1 1) * z) :
    B 1 0 ≠ 0 ∧ 4 * ((B 1 0 : ℝ) ^ 2 * z.im ^ 2) =
      4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) - (B 0 0 + B 1 1) ^ 2 := by
  have hRe := congrArg Complex.re h
  have hMapAux4 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hRe hMapAux4
  have hy := z.im_pos
  have hx : (B 0 0 : ℝ) - B 1 1 = 2 * B 1 0 * z.re := by
    have h' : ((B 0 0 : ℝ) - B 1 1 - 2 * B 1 0 * z.re) * z.im = 0 := by linear_combination hMapAux4
    linarith [(mul_eq_zero.mp h').resolve_right hy.ne']
  refine ⟨fun hc => hs (B 0 0) ?_, ?_⟩
  · rw [hc, Int.cast_zero, mul_zero, zero_mul, sub_eq_zero] at hx
    have hb : (B 0 1 : ℝ) = 0 := by
      rw [hc, Int.cast_zero] at hRe
      linear_combination hRe - z.re * hx
    have hx' : B 0 0 = B 1 1 := by exact_mod_cast hx
    have hb' : B 0 1 = 0 := by exact_mod_cast hb
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hx', hb']
  · linear_combination (4 * (B 1 0 : ℝ)) * hRe + ((B 0 0 : ℝ) - B 1 1 - 2 * B 1 0 * z.re) * hx

theorem exists_conj_reduced_lower_left {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ s : ℤ, A ≠ s • 1) {τ : ℍ} (hτ : IsMobiusTransform A τ τ) :
    ∃ g : SL(2, ℤ),
      IsMobiusTransform ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
        (g • τ) (g • τ) ∧
      ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 ≠ 0 ∧
      3 * (((g : Matrix (Fin 2) (Fin 2) ℤ) * A *
        ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0) ^ 2 ≤ 4 * A.det := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have hC := affineCompatible_conj g hτ
  have hDetAux4 : ((g : Matrix (Fin 2) (Fin 2) ℤ) * A *
      ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hsB : ∀ s : ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) * A *
      ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≠ s • 1 := by
    intro s hB
    refine hs s ?_
    have hA : A = ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
        (g : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    rw [hA, hB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  obtain ⟨hc, hsq⟩ := lower_left_ne_zero_and_im_identity hsB hC.2
  refine ⟨g, hC, hc, ?_⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  rw [← hDetAux4, Matrix.det_fin_two]
  set B := (g : Matrix (Fin 2) (Fin 2) ℤ) * A * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
  have key : (3 : ℝ) * (B 1 0 : ℝ) ^ 2 ≤ ((4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) : ℤ) : ℝ) := by
    push_cast
    nlinarith [sq_nonneg ((B 0 0 + B 1 1 : ℤ) : ℝ), sq_nonneg ((B 1 0 : ℤ) : ℝ)]
  exact_mod_cast key

theorem lower_left_ne_zero_and_disc_neg {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ s : ℤ, A ≠ s • 1) {τ : ℍ} (hτ : IsMobiusTransform A τ τ) :
    A 1 0 ≠ 0 ∧ A.trace ^ 2 < 4 * A.det := by
  obtain ⟨hc, heq⟩ := lower_left_ne_zero_and_im_identity hs hτ.2
  refine ⟨hc, ?_⟩
  have hpos : (0 : ℝ) < 4 * ((A 1 0 : ℝ) ^ 2 * τ.im ^ 2) := by
    have : (0 : ℝ) < (A 1 0 : ℝ) ^ 2 := by positivity
    have := τ.im_pos
    positivity
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have : ((A 0 0 + A 1 1) ^ 2 : ℝ) < 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by linarith
  exact_mod_cast this

end ModularAction
