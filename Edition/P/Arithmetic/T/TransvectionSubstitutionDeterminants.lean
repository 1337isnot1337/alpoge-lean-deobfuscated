/- Reading edition
Proves multiplicativity of substitution determinants and uses diagonal conjugation
doubling the transvection parameter to show that transvections have substitution
determinant one in characteristic zero.
-/

module
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem subst_mul2 (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  unfold subst
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]

theorem subst_one3 (q : MvPolynomial (Fin n) K) : subst 1 q = q := by
  unfold subst
  have h : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [h, aeval_X_left_apply]

abbrev substDet (G : Matrix (Fin n) (Fin n) K) (N : ℕ) : K := LinearMap.det (homogeneousSubstitution5 G N)

private theorem substDet_mul (G H : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    substDet (G * H) N = substDet G N * substDet H N := by
  have h : homogeneousSubstitution5 (G * H) N = (homogeneousSubstitution5 H N).comp (homogeneousSubstitution5 G N) := by
    ext q
    simp [homogeneousSubstitution5, subst_mul2]
  rw [substDet, h, LinearMap.det_comp, mul_comm]

theorem substDet_one (N : ℕ) : substDet (1 : Matrix (Fin n) (Fin n) K) N = 1 := by
  have h : homogeneousSubstitution5 (1 : Matrix (Fin n) (Fin n) K) N = LinearMap.id := by
    ext q
    simp [homogeneousSubstitution5, subst_one3]
  rw [substDet, h, LinearMap.det_id]

theorem diagonal_conj_transvection_eq_double [CharZero K] {i j : Fin n} (hij : i ≠ j) (c : K) :
    Matrix.diagonal (Function.update 1 i 2) * Matrix.transvection i j c *
        Matrix.diagonal (Function.update 1 i 2⁻¹) = Matrix.transvection i j (c + c) := by
  ext a b
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [hij.symm] <;>
    split_ifs <;> simp_all [two_mul]

theorem det_subst_transvection : TransvectionSubstitutionDeterminant := by
  intro K _ _ n N i j c hij
  set x := substDet (Matrix.transvection i j c) N with hx
  have hsq : x * x = x := by
    have h1 : substDet (Matrix.transvection i j (c + c)) N = x * x := by
      rw [← Matrix.transvection_mul_transvection_same (h := hij), substDet_mul]
    have h2 : substDet (Matrix.transvection i j (c + c)) N = x := by
      rw [← diagonal_conj_transvection_eq_double hij, substDet_mul, substDet_mul, mul_right_comm,
        ← substDet_mul, Matrix.diagonal_mul_diagonal]
      have hd : (fun a => Function.update (1 : Fin n → K) i 2 a * Function.update (1 : Fin n → K) i 2⁻¹ a) = 1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp
        · simp [Function.update_of_ne ha]
      rw [hd, show Matrix.diagonal (1 : Fin n → K) = 1 from Matrix.diagonal_one, substDet_one, one_mul]
    rw [← h1, h2]
  have hNonzero : x ≠ 0 := by
    intro h0
    have h := substDet_mul (Matrix.transvection i j c) (Matrix.transvection i j (-c)) N
    rw [Matrix.transvection_mul_transvection_same (h := hij), add_neg_cancel, Matrix.transvection_zero, substDet_one,
      ← hx, h0, zero_mul] at h
    exact one_ne_zero h
  exact mul_left_cancel₀ hNonzero (by rw [hsq, mul_one])

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
