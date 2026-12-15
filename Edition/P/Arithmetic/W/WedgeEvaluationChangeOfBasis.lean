/- Reading edition
Expands the wedge evaluation of a form along its first slot as an alternating sum of
derivation determinants, and proves the change of basis rule for wedge evaluation.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace wedge_evaluation_change_of_basis

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem derivation_eq_sum_dual_mul {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : IsDualDifferentialBasis D' z)
    (E : Derivation L K K) (w : K) : E w = ∑ l, D' l w * E (z l) := by
  have := congrArg E.liftKaehlerDifferential (h.2 w)
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using this

theorem det_derivations_change_of_basis {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : IsDualDifferentialBasis D' z)
    (D : Fin n → Derivation L K K) (v : Fin n → K) : jacobianDet7 D v = jacobianDet7 D z * jacobianDet7 D' v := by
  unfold jacobianDet7
  rw [← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [derivation_eq_sum_dual_mul h (D a) (v i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem det_cons_eq_sum_cofactors {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    jacobianDet7 D (Fin.cons r y) =
      ∑ k : Fin (p + 1), (-1) ^ (k : ℕ) * D k r * jacobianDet7 (D ∘ k.succAbove) y := by
  unfold jacobianDet7
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

theorem wedge_evaluation_expand_first {p t : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K)
    (y : Fin t → Fin p → K) (r : K) :
    wedgeEvaluation D c y r = ∑ k : Fin (p + 1),
      (-1) ^ (k : ℕ) * D k r * ∑ a, c a * jacobianDet7 (D ∘ k.succAbove) (y a) := by
  unfold wedgeEvaluation
  simp_rw [det_cons_eq_sum_cofactors, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end wedge_evaluation_change_of_basis

theorem wedge_evaluation_change_of_basis : wedgeChangeOfBasisStep := by
  intro hStmt L K _ _ _ _ p t D c y r
  refine ⟨fun t' c' y' hf => ?_, fun D' z hD => ⟨?_, ?_, ?_⟩⟩
  · rw [ArithmeticCore.imports.wedge_evaluation_change_of_basis.wedge_evaluation_expand_first, ArithmeticCore.imports.wedge_evaluation_change_of_basis.wedge_evaluation_expand_first]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((hStmt L K p).2 t t' c y c' y').1 hf (D ∘ k.succAbove)]
  · have hz : ∀ l, wedgeEvaluation D' c y (z l) =
        (-1) ^ (l : ℕ) * ∑ a, c a * jacobianDet7 (D' ∘ l.succAbove) (y a) := by
      intro l
      rw [ArithmeticCore.imports.wedge_evaluation_change_of_basis.wedge_evaluation_expand_first, Finset.sum_eq_single l]
      · simp [hD.1 l l]
      · intro k _ hk
        simp [hD.1 k l, hk]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [ArithmeticCore.imports.wedge_evaluation_change_of_basis.wedge_evaluation_expand_first]
    simp_rw [hz]
    exact Finset.sum_congr rfl fun l _ => by ring
  · unfold wedgeEvaluation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ArithmeticCore.imports.wedge_evaluation_change_of_basis.det_derivations_change_of_basis hD D (Fin.cons r (y a))]
    ring
  · unfold wedgeDerivativeEvaluation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ArithmeticCore.imports.wedge_evaluation_change_of_basis.det_derivations_change_of_basis hD D (Fin.cons (c a) (y a))]

end ArithmeticCore.imports
