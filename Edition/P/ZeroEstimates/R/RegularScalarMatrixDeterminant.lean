/- Reading edition
Computes the determinant of the regular representation of a scalar matrix as the algebra
norm of its scalar raised to the matrix size.
-/

module
public import P.ZeroEstimates.F.FieldReductionBasics

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.NormValuation

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem det_reg_smul_one (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) :
    (reg2 ω (a • (1 : Matrix κ κ O))).det = Algebra.norm ℤ a ^ Fintype.card κ := by
  have h : reg2 ω (a • (1 : Matrix κ κ O)) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ κ ℤ) (Algebra.leftMulMatrix ω a) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    rw [Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
    by_cases hki : k = i
    · subst hki
      simp [reg2]
    · simp [reg2, hki]
  rw [h, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Algebra.norm_eq_matrix_det ω]

end ZeroEstimates.Field.NormValuation
