/- Reading edition
Factors the product of jet evaluation and interpolation matrices into lower triangular
blocks and proves the resulting maps preserve the required monotone subspace chains.
-/

module

public import P.Zeta.N.NodeDigitExpansionMatrices
public import P.Auxiliary.T.TriangularMatricesPreserveTensorFlags
public import P.Auxiliary.B.BlockDiagonalStackLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

variable {A : ArithmeticModel} {k : ℕ} (node : Fin k → ℤ)

namespace PullLemmas

def glue2 (b : ℕ) (v : Fin k) : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
  multMatrix (Polynomial.taylor (node v) (nodePolyExcept node v ^ (2 * b))) (2 * b) (2 * b)

theorem jet_mul_interp_eq_blockDiagonal (b : ℕ) : nodeJetMatrix node b * interpolationDigitMatrix node b = Matrix.blockDiagonal (glue2 node b) := by
  rw [tangent_mul_witness_block_diag]
  ext ⟨m, v⟩ ⟨m', v'⟩
  simp [Matrix.blockDiagonal_apply, glue2]

theorem jetBlock_apply_of_lt (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) : glue2 node b v i j = 0 := by
  simp only [glue2, multMatrix]
  rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (show (i : ℕ) < j from h))]

theorem jetBlock_diag (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    glue2 node b v i i = (nodePolyExcept node v).eval (node v) ^ (2 * b) := by
  simp only [glue2, multMatrix]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
    Polynomial.eval_pow]

theorem nodePolyExcept_eval_ne_zero (hinj : Function.Injective node) (v : Fin k) : (nodePolyExcept node v).eval (node v) ≠ 0 := by
  simp only [nodePolyExcept, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem cast_jetBlock_diag_ne_zero (hinj : Function.Injective node) (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    intMatrixCast ℚ (glue2 node b v) i i ≠ 0 := by
  simp only [intMatrixCast, Matrix.map_apply, jetBlock_diag]
  exact_mod_cast pow_ne_zero _ (nodePolyExcept_eval_ne_zero node hinj v)

theorem cast_jetBlock_apply_of_lt (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) :
    intMatrixCast ℚ (glue2 node b v) i j = 0 := by
  simp [intMatrixCast, Matrix.map_apply, jetBlock_apply_of_lt node b v i j h]

theorem cast_jet_mul_interp_eq_blockDiagonal (b : ℕ) :
    intMatrixCast ℚ (nodeJetMatrix node b) * intMatrixCast ℚ (interpolationDigitMatrix node b) = Matrix.blockDiagonal fun v => intMatrixCast ℚ (glue2 node b v) := by
  have h : intMatrixCast ℚ (nodeJetMatrix node b * interpolationDigitMatrix node b) = intMatrixCast ℚ (nodeJetMatrix node b) * intMatrixCast ℚ (interpolationDigitMatrix node b) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← h, jet_mul_interp_eq_blockDiagonal]
  exact Matrix.blockDiagonal_map _ _ Int.cast_zero

theorem is_unit_det_jet_mul_interpolation (hinj : Function.Injective node) (b : ℕ) :
    IsUnit (intMatrixCast ℚ (nodeJetMatrix node b) * intMatrixCast ℚ (interpolationDigitMatrix node b)).det := by
  rw [cast_jet_mul_interp_eq_blockDiagonal, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => cast_jetBlock_apply_of_lt node b v i j (OrderDual.toDual_lt_toDual.mp h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => cast_jetBlock_diag_ne_zero node hinj b v i

theorem comap_jet_mul_interp_eq_self (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    (stackJetSubspaces U).comap2 (intMatrixCast ℚ (nodeJetMatrix node b) * intMatrixCast ℚ (interpolationDigitMatrix node b)) = stackJetSubspaces U := by
  rw [cast_jet_mul_interp_eq_blockDiagonal]
  unfold stackJetSubspaces
  rw [SubmoduleModel.Sub.comap_stack_blockDiagonal]
  congr 1
  funext v
  exact comap_sigmaTensor_of_lowerTriangular (hU v) (cast_jetBlock_apply_of_lt node b v) (cast_jetBlock_diag_ne_zero node hinj b v)

end PullLemmas

theorem map_interp_and_jet_eq (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    ((stackJetSubspaces U).map (intMatrixCast ℚ (interpolationDigitMatrix node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = pull node b (stackJetSubspaces U) ∧
      ((pull node b (stackJetSubspaces U)).map (intMatrixCast ℚ (nodeJetMatrix node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = stackJetSubspaces U := by
  have hD := PullLemmas.is_unit_det_jet_mul_interpolation node hinj b
  rw [Matrix.det_mul] at hD
  have hT : IsUnit (intMatrixCast ℚ (nodeJetMatrix node b)).det := isUnit_of_mul_isUnit_left hD
  have hP : IsUnit (intMatrixCast ℚ (interpolationDigitMatrix node b)).det := isUnit_of_mul_isUnit_right hD
  have hV := PullLemmas.comap_jet_mul_interp_eq_self (A := A) node hinj b hU
  unfold pull
  constructor
  · rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)]
    have hMatMulInvCancel : intMatrixCast ℚ (nodeJetMatrix node b) =
        (intMatrixCast ℚ (nodeJetMatrix node b) * intMatrixCast ℚ (interpolationDigitMatrix node b)) * (intMatrixCast ℚ (interpolationDigitMatrix node b))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [hMatMulInvCancel, ← SubmoduleModel.Sub.comap_comap2, hV]
  · rw [SubmoduleModel.Sub.map_comap_eq2, SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ hT) (Matrix.nonsing_inv_mul _ hT),
      SubmoduleModel.Sub.comap_top2, top_inf_eq]

end NodeDegreeBounds

end ZetaTheory.Probabilistic
