import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Testing all maximal minor ratios by changing one row at a time -/

namespace MinorCoordinates

variable {n : Type} [Fintype n] [DecidableEq n]

-- Project 01 · P.M19191 · lines 22–32 · adapted
/-- The division-free form of the row identity works even for singular matrices. -/
theorem cleared {R : Type} [CommRing R] (M : Matrix n n R) (r : n → R) (j : n) :
    ∑ k, M k j * (M.updateRow k r).det = M.det * r j := by
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
    Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] using
    congrFun (Matrix.mulVec_cramer M.transpose r) j

variable {K : Type} [Field K]

/-- Divide a replacement determinant by the reference determinant to get the corresponding coordinate. -/
theorem recover (M : Matrix n n K) (hM : M.det ≠ 0) (r : n → K) (j : n) :
    ∑ k, (M.updateRow k r).det / M.det * M k j = r j := by
  calc
    _ = (∑ k, M k j * (M.updateRow k r).det) / M.det := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = r j := by rw [cleared, mul_div_cancel_left₀ _ hM]

-- Project 01 · P.M19191 · lines 63–69 · adapted
/-- Lift the entries to the subring before taking the determinant. -/
theorem det_mem (O : Subring K) (X : Matrix n n K) (h : ∀ i j, X i j ∈ O) :
    X.det ∈ O := by
  let Y := Matrix.of fun i j => (⟨X i j, h i j⟩ : O)
  have lift : O.subtype.mapMatrix Y = X := rfl
  rw [← lift, ← RingHom.map_det]
  exact Y.det.property

/-- For a fixed nonzero reference minor, it suffices to test each single-row
replacement. The new rows may come from an infinite family. -/
theorem test_one_row {ι : Type} (O : Subring K) (A : Matrix ι n K) (B : n → ι)
    (hB : (A.submatrix B id).det ≠ 0) :
    (∀ C : n → ι, (A.submatrix C id).det / (A.submatrix B id).det ∈ O) ↔
      ∀ k i, (A.submatrix (Function.update B k i) id).det / (A.submatrix B id).det ∈ O := by
  refine ⟨fun h k i => h (Function.update B k i), ?_⟩
  intro single C
  let M := A.submatrix B id
  let X := Matrix.of fun i k => (M.updateRow k (A (C i))).det / M.det
  -- The rows of X are the coordinates of the selected rows in the reference basis.
  have factor : A.submatrix C id = X * M := by
    ext i j
    exact (recover M hB (A (C i)) j).symm
  have entries : ∀ i k, X i k ∈ O := by
    intro i k
    have replace : A.submatrix (Function.update B k (C i)) id = M.updateRow k (A (C i)) := by
      ext l j
      by_cases h : l = k <;> simp [M, h]
    have h := single k (C i)
    rw [replace] at h
    exact h
  rw [factor, Matrix.det_mul, mul_div_cancel_right₀ _ hB]
  exact det_mem O X entries

end MinorCoordinates
