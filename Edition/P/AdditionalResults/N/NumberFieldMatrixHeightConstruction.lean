/- Reading edition
Uses the normalized number field height formula and an auxiliary hypothesis to construct a
matrix from a family of witnesses with nonzero scaling factors.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.L.LocalDeterminantDefectsAndGlobalHeights
import P.Heights.H.HeightBoundedCommonDenominators
import P.AdditionalResults.N.NumberFieldPlacesAndHeightBaseChange
set_option autoImplicit false

open Module
theorem CanonicalHeights2.P.matrix_construction_of_height_formula (he : CanonicalHeights2.HeightNormalization) (hk : CanonicalHeights2.ProjectiveHeightLaws) : CanonicalHeights2.SectionDefectHeightBounds := by
  intro F r D A fd hD h0 hA
  have : NumberField F := ⟨⟩
  choose y hy c c0 hc using hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) F, ∀ i, y i = algebraMap F CanonicalHeights2.Q ∘ B i := ⟨fun i j => ⟨y i j, hy i j⟩, fun _ => rfl⟩
  have e : A = Matrix.diagonal c * B.map (algebraMap F CanonicalHeights2.Q) := by
    ext i j
    rw [Matrix.diagonal_mul, hc i, hB i]
    rfl
  have hDetNeZero : B.det ≠ 0 := fun z => h0 (by
    rw [e, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero])
  have d : ∀ v, CanonicalHeights2.orthogonalityDefect v A = CanonicalHeights2.P.LocalDeterminantDefects.logDetDefect v (B.map (algebraMap F CanonicalHeights2.Q)) := fun v => by
    rw [← CanonicalHeights2.P.LocalDeterminantDefects.defect_diagonal_mul v (e ▸ h0), ← e]
    rfl
  have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have l : ∑ i, Height.logHeight (B i) + finrank ℚ F * (r * Real.log r) ≤ D * (∑ i, CanonicalHeights2.ht (A i) + r * Real.log r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (add_nonneg
      (Finset.sum_nonneg fun i _ => (hk _ _ (A i) (A i)).1) (mul_nonneg r.cast_nonneg (Real.log_natCast_nonneg r))))
    rw [mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hk _ _ (A i) (A i)).2.1 (y i) ⟨c i, c0 i, hc i⟩, hB i, he (Fin r) F _ (B i), mul_div_cancel₀ _ n0.ne']
  have k := CanonicalHeights2.P.LocalDeterminantDefects.matrix_construction_of_height_formula (algebraMap F CanonicalHeights2.Q) (fun _ n _ h => CanonicalHeights2.P.IntegralEmbeddings.abs_le_one_of_is_integral n h) (fun _ _ h => BoundContext.logHeight_eq_sum_place_logs h) hDetNeZero
  simp only [d]
  exact ⟨fun P v hWitness => (k.1 P v hWitness).trans l, fun φ v hWitness => (k.2 φ v hWitness).trans l⟩
