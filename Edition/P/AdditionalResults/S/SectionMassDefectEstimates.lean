/- Reading edition
Instantiates matrix estimates over an absolute value, including bounded-inverse square
submatrices, row-height bounds on the mass defect of invertible matrices, and logarithmic
derivation frame bounds, using log r! ≤ r log r.
-/

import Mathlib
import P.AdditionalResults.H.HadamardDefectAndLogGapBounds
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

namespace X

lemma log_det_defect_eq {L : Type} [Field L] {r : ℕ} (v : AbsoluteValue L ℝ)
    (M : Matrix (Fin r) (Fin r) L) : logDetDefect2 v M = logDetDefect3 v M := rfl

lemma log_factorial_le_mul_log2 (r : ℕ) : Real.log (r.factorial : ℝ) ≤ r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)

lemma two_log_aux_le_transfer_cost {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) :
    2 * Real.log (detBoundFactor v r) ≤ 2 * Resultant3.transferCost v r := by
  by_cases hWitness : IsNonarchimedean ⇑v
  · simp [detBoundFactor, Resultant3.transferCost, hWitness]
  · have h1 : detBoundFactor v r = (r.factorial : ℝ) * (r : ℝ) ^ r := by simp [detBoundFactor, hWitness]
    have h2 : Resultant3.transferCost v r = 2 * r * Real.log r := by simp [Resultant3.transferCost, hWitness]
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have hp : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (by exact_mod_cast h) r
      rw [Real.log_mul hf.ne' hp.ne', Real.log_pow]
      have := log_factorial_le_mul_log2 r
      linarith

theorem exists_bounded_inverse_submatrix : Resultant3.exists_bounded_normalized_minor := by
  intro L _ v r r' S hS
  obtain ⟨g, hg, hgSpec, hle⟩ := TwoEmbeddingInterpolation.exists_bounded_normalized_minor v S (Fintype.linearIndependent_iff.mpr fun d hd => by
    have hSd : S.mulVec d = 0 := by
      funext l
      have h := congrFun hd l
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
    exact fun i => congrFun (hS d hSd) i)
  exact ⟨⟨g, hg⟩, hgSpec, hle⟩

theorem log_ratio_le_det_defects2 : Resultant3.log_ratio_le_det_defects := by
  intro L _ v r r' M M' S T la la' a a' hM hM' hT hTEq hTPrime ha hla hProdLe26
  have h := log_gap_le_hadamardDefects v M M' S T la la' a a' hM hM' hT hTEq hTPrime ha hla hProdLe26
  have hk := two_log_aux_le_transfer_cost v r
  rw [log_det_defect_eq, log_det_defect_eq]
  linarith

theorem mass_defect_le_row_heights : Resultant3.log_det_defect_le_row_heights := by
  intro L _ _ r M hM
  obtain ⟨h1, h2⟩ := TwoEmbeddingInterpolation.log_det_defect_le_row_heights M hM
  have hl := log_factorial_le_mul_log2 r
  have hn : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl hn
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨fun S => ?_, fun v => ?_⟩
  · have h := h1 S
    simp only [log_det_defect_eq]
    linarith
  · have h := h2 v
    rw [log_det_defect_eq]
    linarith

theorem log_derivation_frames_holds : Resultant3.exists_common_evaluation_bases := by
  intro L instL ι _ _ V V' g Z Z' hVAux hg hZSqLower
  obtain ⟨z, z', c, hz, hz', hd, hd', H⟩ := TwoEmbeddingInterpolation.exists_common_evaluation_bases V V' g Z Z' hVAux hg hZSqLower
  refine ⟨z, z', c, hz, hz', hd, hd', fun v s t a a' hst ht ha hla hProdLe26 => ?_⟩
  have h := H v s t a a' hst ht ha hla hProdLe26
  have hk := two_log_aux_le_transfer_cost v (growthRate V Z)
  rw [log_det_defect_eq, log_det_defect_eq]
  linarith

end X

end TwoEmbeddingInterpolation
