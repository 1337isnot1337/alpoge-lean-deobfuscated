/- Reading edition
Proves that the characteristic polynomial of a polynomial evaluated at a companion matrix
is the product over roots, by conjugating the companion matrix to a lower triangular form
with a Newton basis.
-/

module
public import P.Arithmetic.R.RecursiveRootInvariantsAndFactorizationPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
open Polynomial

variable {R : Type} [CommRing R]

private def extendByZero4 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def initialFactorProduct {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (extendByZero4 a i))

private theorem initial_factor_product_succ {n : ℕ} (a : Fin n → R) (k : ℕ) :
    initialFactorProduct a (k + 1) = initialFactorProduct a k * (X - C (extendByZero4 a k)) :=
  Finset.prod_range_succ _ _

private theorem monic_initial_factor_product {n : ℕ} (a : Fin n → R) (k : ℕ) : (initialFactorProduct a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem nat_degree_initial_factor_product [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (initialFactorProduct a k).natDegree = k := by
  rw [initialFactorProduct, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem initial_factor_product_eq_prod {n : ℕ} (a : Fin n → R) : initialFactorProduct a n = ∏ i, (X - C (a i)) := by
  rw [initialFactorProduct, ← Fin.prod_univ_eq_prod_range]
  simp [extendByZero4]

private def initialProductCoeffMatrix {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (initialFactorProduct a k).coeff i

private def lowerBidiagonal {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem is_unit_initial_product_coeff_matrix [Nontrivial R] {n : ℕ} (a : Fin n → R) : IsUnit (initialProductCoeffMatrix a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => initialFactorProduct a k)
    fun k => (nat_degree_initial_factor_product a k).le
  rw [Matrix.isUnit_iff_isUnit_det, initialProductCoeffMatrix, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (initialFactorProduct a k).coeff k = 1 := fun k => by
    have := (monic_initial_factor_product a k).coeff_natDegree
    rwa [nat_degree_initial_factor_product] at this
  simp [hd]

private theorem companion_row_dot_coeff {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, companionMatrix n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [companionMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have hSuccNeSuccM : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [hSuccNeSuccM, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem companion_mul_coeff_matrix_eq [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    companionMatrix n (∏ i, (X - C (a i))) * initialProductCoeffMatrix a = initialProductCoeffMatrix a * lowerBidiagonal a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [initialProductCoeffMatrix, Matrix.of_apply]
  rw [companion_row_dot_coeff]
  have hsplit : ∀ j : Fin n, (initialFactorProduct a j).coeff i * lowerBidiagonal a j k =
      (if j = k then (initialFactorProduct a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (initialFactorProduct a j).coeff i else 0) := fun j => by
    simp only [lowerBidiagonal, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : extendByZero4 a k = a k := by simp [extendByZero4]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (initial_factor_product_succ a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← initial_factor_product_eq_prod, mul_comm (initialFactorProduct a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (initialFactorProduct a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [nat_degree_initial_factor_product]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (initialFactorProduct a k).coeff    (n - 1) = 1 := by
      have := (monic_initial_factor_product a k).coeff_natDegree
      rw [nat_degree_initial_factor_product] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (initialFactorProduct a) hn, hsucc]; ring

private theorem diag_mul_of_lower_triangular {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_lower_triangular_and_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [diag_mul_of_lower_triangular ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aeval_intertwine {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem split_companion_aeval_charpoly : SplitCompanionAevalCharpoly := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := is_unit_initial_product_coeff_matrix a
  have hL : (lowerBidiagonal a).IsLowerTriangular := fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have hJLtK : j < k := hjk
    have h1 : j ≠ k := hJLtK.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := hJLtK; omega
    simp [lowerBidiagonal, h1, h2]
  have hconj : aeval (companionMatrix n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (lowerBidiagonal a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aeval_intertwine (companion_mul_coeff_matrix_eq a) h, ← hU, ← Matrix.coe_units_inv, mul_assoc,
      Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (lowerBidiagonal a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_lower_triangular_and_diag hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_lower_triangular_and_diag hL h).2]
  simp [lowerBidiagonal]

end ArithmeticCore.One
