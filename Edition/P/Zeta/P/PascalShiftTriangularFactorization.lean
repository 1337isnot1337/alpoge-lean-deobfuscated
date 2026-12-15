/- Reading edition
Relates Pascal shift matrices to Taylor coefficients and, when u − v is a unit, factors
the shifts at v and reversed u through a common invertible matrix and unit triangular
factors.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.PascalShiftFactorization
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private theorem pascalShift_mul_coeff_eq_taylor (s : R) (P : Polynomial R) (hP : P.natDegree ≤ r) (i : Fin (r + 1)) :
    ∑ m : Fin (r + 1), pascalShiftMatrix r s i m * P.coeff m = (Polynomial.taylor s P).coeff i := by
  rw [Polynomial.taylor_apply, Polynomial.comp_eq_sum_left,
    Polynomial.sum_over_range' P (fun n => by simp) (r + 1) (by omega), Polynomial.finsetSum_coeff, Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [pascalShiftMatrix]
  ring

private theorem det_binomial_matrix2 (s : R) : (pascalShiftMatrix r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [pascalShiftMatrix]
  · intro i j hij
    simp only [pascalShiftMatrix]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hij)]
    simp

private def twoPointBasisPolynomial (u v : R) (l : ℕ) : Polynomial R :=
  (Polynomial.X - Polynomial.C v) ^ l * (Polynomial.X - Polynomial.C u) ^ (r - l)

private theorem natDegree_twoRootPoly_le (u v : R) (l : Fin (r + 1)) : (twoPointBasisPolynomial r u v l).natDegree ≤ r := by
  unfold twoPointBasisPolynomial
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := (Polynomial.natDegree_pow_le (p := Polynomial.X - Polynomial.C v) (n := (l : ℕ))).trans
    (Nat.mul_le_mul_left (l : ℕ) (Polynomial.natDegree_X_sub_C_le v))
  have h2 := (Polynomial.natDegree_pow_le (p := Polynomial.X - Polynomial.C u) (n := r - l)).trans
    (Nat.mul_le_mul_left (r - l) (Polynomial.natDegree_X_sub_C_le u))
  have := l.isLt
  simp only [mul_one] at h1 h2
  omega

private theorem taylor_twoRootPoly_right (u v : R) (l : ℕ) :
    Polynomial.taylor v (twoPointBasisPolynomial r u v l) =
      Polynomial.X ^ l * (Polynomial.X + Polynomial.C (v - u)) ^ (r - l) := by
  simp only [twoPointBasisPolynomial, Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
  ring

private theorem taylor_twoRootPoly_left (u v : R) (l : ℕ) :
    Polynomial.taylor u (twoPointBasisPolynomial r u v l) =
      Polynomial.X ^ (r - l) * (Polynomial.X + Polynomial.C (u - v)) ^ l := by
  simp only [twoPointBasisPolynomial, Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
  ring

theorem pascalShift_triangular_factorization (u v : R) (huv : IsUnit (u - v)) :
    ∃ C T₁ T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R, IsUnit C.det ∧
      pascalShiftMatrix r v = T₁ * C ∧ (pascalShiftMatrix r u).submatrix Fin.rev id = T₂ * C ∧
      T₁.BlockTriangular OrderDual.toDual ∧ (∀ i, IsUnit (T₁ i i)) ∧
      T₂.BlockTriangular id ∧ ∀ i, IsUnit (T₂ i i) := by
  have hvu : IsUnit (v - u) := by
    rw [show v - u = -(u - v) by ring]; exact huv.neg
  set B : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun m l => (twoPointBasisPolynomial r u v l).coeff m
  set T₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of fun i l => (Polynomial.taylor v (twoPointBasisPolynomial r u v l)).coeff i
  set T₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of fun i l => (Polynomial.taylor u (twoPointBasisPolynomial r u v l)).coeff (Fin.rev i)
  have h1 : pascalShiftMatrix r v * B = T₁ := by
    ext i l
    simp only [Matrix.mul_apply, B, T₁, Matrix.of_apply]
    exact pascalShift_mul_coeff_eq_taylor r v _ (natDegree_twoRootPoly_le r u v l) i
  have h2 : (pascalShiftMatrix r u).submatrix Fin.rev id * B = T₂ := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, B, T₂, Matrix.of_apply]
    exact pascalShift_mul_coeff_eq_taylor r u _ (natDegree_twoRootPoly_le r u v l) (Fin.rev i)
  have hT₁ : T₁.BlockTriangular OrderDual.toDual := by
    intro i l hIL
    have hil : (i : ℕ) < l := by simpa using hIL
    simp only [T₁, Matrix.of_apply, taylor_twoRootPoly_right, Polynomial.coeff_X_pow_mul']
    split_ifs <;> first | omega | rfl
  have hDiagUnitFirst : ∀ i, IsUnit (T₁ i i) := by
    intro i
    simp only [T₁, Matrix.of_apply, taylor_twoRootPoly_right, Polynomial.coeff_X_pow_mul', le_refl, ↓reduceIte,
      Nat.sub_self, Polynomial.coeff_X_add_C_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_zero]
    exact hvu.pow _
  have hT₂ : T₂.BlockTriangular id := by
    intro i l hIL
    have hil : (l : ℕ) < i := hIL
    have hi := i.isLt
    simp only [T₂, Matrix.of_apply, taylor_twoRootPoly_left, Fin.val_rev, mul_comm (Polynomial.X ^ (r - (l : ℕ))),
      Polynomial.coeff_mul_X_pow']
    split_ifs <;> first | omega | rfl
  have hDiagUnitSecond : ∀ i, IsUnit (T₂ i i) := by
    intro i
    have hi := i.isLt
    simp only [T₂, Matrix.of_apply, taylor_twoRootPoly_left, Fin.val_rev, mul_comm (Polynomial.X ^ (r - (i : ℕ))),
      Polynomial.coeff_mul_X_pow']
    split_ifs with h
    swap
    · omega
    rw [show r + 1 - ((i : ℕ) + 1) - (r - (i : ℕ)) = 0 by omega, Polynomial.coeff_X_add_C_pow]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact huv.pow _
  have hB : IsUnit B.det := by
    have hd := congrArg Matrix.det h1
    rw [Matrix.det_mul, det_binomial_matrix2, one_mul, Matrix.det_of_isLowerTriangular _ hT₁] at hd
    rw [hd]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun i _ => hDiagUnitFirst i
  refine ⟨B⁻¹, T₁, T₂, Matrix.isUnit_nonsing_inv_det B hB, ?_, ?_, hT₁, hDiagUnitFirst, hT₂, hDiagUnitSecond⟩
  · rw [← h1, Matrix.mul_nonsing_inv_cancel_right _ _ hB]
  · rw [← h2, Matrix.mul_nonsing_inv_cancel_right _ _ hB]

end ZetaTheory.ProjectiveLineShells.PascalShiftFactorization
