/- Reading edition
Constructs an integer matrix intertwining two matrices with equal determinant and trace,
relating their fixed points, whose determinant is the product of their lower-left entries.
-/

module

public import P.AdditionalResults.M.ModularReductionWitnessPredicate

@[expose] public section

open scoped UpperHalfPlane

namespace ModularAction

theorem exists_intertwiner_of_lower_rows {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ} (hDet29 : A₁.det = A₂.det)
    (hTraceZero10 : A₁.trace = A₂.trace) {τ₁ τ₂ : ℍ}
    (hDenomEq5 : (A₁ 1 0 : ℂ) * τ₁ + A₁ 1 1 = A₂ 1 0 * τ₂ + A₂ 1 1) (hc : A₁ 1 0 ≠ 0) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, Y * A₁ = A₂ * Y ∧ IsMobiusTransform Y τ₁ τ₂ ∧
      Y.det = A₁ 1 0 * A₂ 1 0 := by
  have ht : A₁ 0 0 + A₁ 1 1 = A₂ 0 0 + A₂ 1 1 := by simpa [Matrix.trace_fin_two] using hTraceZero10
  have hd : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * A₁ 1 0 = A₂ 0 0 * A₂ 1 1 - A₂ 0 1 * A₂ 1 0 := by
    simpa [Matrix.det_fin_two] using hDet29
  have hTraceComplexEq : (A₁ 0 0 : ℂ) + A₁ 1 1 = A₂ 0 0 + A₂ 1 1 := by exact_mod_cast ht
  have hLowerLeftImEq : (A₁ 1 0 : ℝ) * τ₁.im = A₂ 1 0 * τ₂.im := by simpa using congrArg Complex.im hDenomEq5
  have hc' : (A₁ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hsq : 0 < (A₁ 1 0 : ℝ) ^ 2 * τ₁.im := mul_pos (by positivity) τ₁.im_pos
  have key : (A₁ 1 0 * A₂ 1 0 : ℝ) * τ₂.im = (A₁ 1 0 : ℝ) ^ 2 * τ₁.im := by
    linear_combination -(A₁ 1 0 : ℝ) * hLowerLeftImEq
  have hpos : (0 : ℝ) < A₁ 1 0 * A₂ 1 0 :=
    (pos_iff_pos_of_mul_pos (key ▸ hsq)).mpr τ₂.im_pos
  refine ⟨!![A₁ 1 0, A₂ 0 0 - A₁ 0 0; 0, A₂ 1 0], ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.eta_fin_two A₁, Matrix.eta_fin_two A₂]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination -hd + A₂ 0 0 * ht
    · linear_combination A₂ 1 0 * ht
  · simp only [Matrix.det_fin_two_of]
    exact_mod_cast (by linarith : (0 : ℝ) < A₁ 1 0 * A₂ 1 0 - (A₂ 0 0 - A₁ 0 0) * 0)
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination hDenomEq5 - hTraceComplexEq
  · simp [Matrix.det_fin_two_of]

end ModularAction
