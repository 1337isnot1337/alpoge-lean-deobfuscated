/- Reading edition
Relates binomial shift matrices to coefficients of translated polynomials and bounds
degrees of node cofactor products. Shows the binomial shift of the adjoint projector
factors as a lower triangular matrix with diagonal powers times a selection.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.N.NodeFactorDefinitions

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeTriangular

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ}

theorem sum_binomShift_mul_coeff (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, ZetaTheory.Probabilistic.StackedRelative.binomShiftMatrix c b N a n * f.coeff n =
      (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [ZetaTheory.Probabilistic.StackedRelative.binomShiftMatrix, Matrix.of_apply]
  ring

theorem natDegree_nodeCofactor_le (F : UniformNodeData A k) (w : Fin k) : (F.nodePolyExcept2 w).natDegree ≤ k - 1 := by
  unfold UniformNodeData.nodePolyExcept2
  apply le_of_eq
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ w),
    Finset.card_univ, Fintype.card_fin]

theorem natDegree_jetBasisPoly_lt (F : UniformNodeData A k) (j : Fin (2 * F.radius8)) (w : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.nodePolyExcept2 w ^ (2 * F.radius8)).natDegree <
      k * (2 * F.radius8) := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ))
    (q := F.nodePolyExcept2 w ^ (2 * F.radius8))
  have h2 : ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) :=
    Polynomial.natDegree_pow_le_of_le _ (Polynomial.natDegree_X_sub_C_le _) |>.trans (by simp)
  have h3 : (F.nodePolyExcept2 w ^ (2 * F.radius8)).natDegree ≤ 2 * F.radius8 * (k - 1) :=
    Polynomial.natDegree_pow_le_of_le _ (natDegree_nodeCofactor_le F w)
  have hj := j.2
  have hk := F.two_le
  have h4 : 2 * F.radius8 * (k - 1) + 2 * F.radius8 = k * (2 * F.radius8) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem exists_lowerTriangular_factorization (F : UniformNodeData A k) (v : Fin k) :
    ∃ T : Matrix (Fin (2 * F.radius8)) (Fin (2 * F.radius8)) ℤ, (∀ i j, i < j → T i j = 0) ∧
      (∀ i, T i i = F.nodePolyExceptEval v ^ (2 * F.radius8)) ∧
      ZetaTheory.Probabilistic.StackedRelative.binomShiftMatrix (F.node v) (2 * F.radius8) (k * (2 * F.radius8)) * F.nodeInterpolationMatrix =
        T * selectionMatrix ℤ (fun j : Fin (2 * F.radius8) => (j, v)) := by
  set Q : ℤ[X] := (F.nodePolyExcept2 v).comp (Polynomial.X + Polynomial.C (F.node v)) with hQ
  have hQConstCoeff : Q.coeff 0 = F.nodePolyExceptEval v := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, UniformNodeData.nodePolyExceptEval]
  refine ⟨Matrix.of fun a j => ((Polynomial.X : ℤ[X]) ^ (j : ℕ) * Q ^ (2 * F.radius8)).coeff a,
    fun a j h => ?_, fun a => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 (show (a : ℕ) < j from h))]
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hQConstCoeff]
  · ext a ⟨j, w⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [UniformNodeData.nodeInterpolationMatrix, Matrix.of_apply]
    rw [sum_binomShift_mul_coeff _ _ _ _ (natDegree_jetBasisPoly_lt F j w)]
    simp only [selectionMatrix, Prod.mk.injEq]
    by_cases hw : w = v
    · subst hw
      simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · simp only [hw, and_false, if_false, mul_zero, Finset.sum_const_zero]
      have hX : (Polynomial.X : ℤ[X]) ∣ (F.nodePolyExcept2 w).comp (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, UniformNodeData.nodePolyExcept2,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ v⟩) (by simp)
      have hd : (Polynomial.X : ℤ[X]) ^ (2 * F.radius8) ∣
          ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.nodePolyExcept2 w ^ (2 * F.radius8)).comp
            (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX _) _
      exact (Polynomial.X_pow_dvd_iff.1 hd) a a.2

end ZetaTheory.Probabilistic.NodeTriangular
