/- Reading edition
Intertwines the companion matrix of a split polynomial with a lower bidiagonal root matrix
through the Newton basis matrix built from partial root products. It then computes the
characteristic polynomial of a polynomial evaluated at the companion matrix.
-/

import P.ExplicitBounds.R.RootInvariantListStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open Polynomial

variable {R : Type} [CommRing R]

private def rootOrZero {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def partialRootProduct {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (rootOrZero a i))

private theorem partial_root_product_succ {n : ℕ} (a : Fin n → R) (k : ℕ) :
    partialRootProduct a (k + 1) = partialRootProduct a k * (X - C (rootOrZero a k)) :=
  Finset.prod_range_succ _ _

private theorem partial_root_product_monic {n : ℕ} (a : Fin n → R) (k : ℕ) : (partialRootProduct a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem partial_root_product_nat_degree [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (partialRootProduct a k).natDegree = k := by
  rw [partialRootProduct, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem partial_root_product_full {n : ℕ} (a : Fin n → R) : partialRootProduct a n = ∏ i,
    (X - C (a i)) := by
  rw [partialRootProduct, ← Fin.prod_univ_eq_prod_range]
  simp [rootOrZero]

private def newtonBasisMatrix {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (partialRootProduct a k).coeff i

private def rootBidiagonalMatrix {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem newton_basis_matrix_is_unit [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (newtonBasisMatrix a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => partialRootProduct a k)
    fun k => (partial_root_product_nat_degree a k).le
  rw [Matrix.isUnit_iff_isUnit_det, newtonBasisMatrix, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (partialRootProduct a k).coeff k = 1 := fun k => by
    have := (partial_root_product_monic a k).coeff_natDegree
    rwa [partial_root_product_nat_degree] at this
  simp [hd]

private theorem companion_mul_coeff_sum {n : ℕ} (g p : R[X]) (i : Fin n) :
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

private theorem companion_intertwines_bidiagonal [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    companionMatrix n (∏ i, (X - C (a i))) * newtonBasisMatrix a = newtonBasisMatrix a * rootBidiagonalMatrix a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [newtonBasisMatrix, Matrix.of_apply]
  rw [companion_mul_coeff_sum]
  have hsplit : ∀ j : Fin n, (partialRootProduct a j).coeff i * rootBidiagonalMatrix a j k =
      (if j = k then (partialRootProduct a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (partialRootProduct a j).coeff i else 0) := fun j => by
    simp only [rootBidiagonalMatrix, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : rootOrZero a k = a k := by simp [rootOrZero]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (partial_root_product_succ a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← partial_root_product_full, mul_comm (partialRootProduct a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (partialRootProduct a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [partial_root_product_nat_degree]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (partialRootProduct a k).coeff    (n - 1) = 1 := by
      have := (partial_root_product_monic a k).coeff_natDegree
      rw [partial_root_product_nat_degree] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (partialRootProduct a) hn, hsucc]; ring

private theorem lower_triangular_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem aeval_lower_triangular_and_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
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
      rw [lower_triangular_mul_diag ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem aeval_intertwines {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem charpoly_aeval_split_companion : companionCharpolyEval := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := newton_basis_matrix_is_unit a
  have hL : (rootBidiagonalMatrix a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have hJLtK : j < k := hjk
    have h1 : j ≠ k := hJLtK.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := hJLtK; omega
    simp [rootBidiagonalMatrix, h1, h2]
  have hconj : aeval (companionMatrix n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (rootBidiagonalMatrix a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← aeval_intertwines (companion_intertwines_bidiagonal a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (rootBidiagonalMatrix a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (aeval_lower_triangular_and_diag hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (aeval_lower_triangular_and_diag hL h).2]
  simp [rootBidiagonalMatrix]

end ArithBounds.ProjectiveEstimates.LevelBounds
