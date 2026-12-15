/- Reading edition
Defines the block-diagonal sum of two Fin-indexed matrices and proves its entry formulas
and compatibility with multiplication, addition, negation, scaling, transpose, identity,
entrywise maps and inverses.
-/

import P.MixedShimura.B.BoxCommutatorIndexFormulas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LT.BlockSum
open Matrix Complex Siegel2

section D
variable {R : Type} {m₁ m₂ n₁ n₂ : ℕ}
def blockDiagonal3 [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

variable [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
@[simp] theorem blockSum_apply_left_left (i : Fin m₁) (j : Fin n₁) : blockDiagonal3 A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [blockDiagonal3]
@[simp] theorem blockSum_apply_left_right (i : Fin m₁) (j : Fin n₂) : blockDiagonal3 A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockDiagonal3]
@[simp] theorem blockSum_apply_right_left (i : Fin m₂) (j : Fin n₁) : blockDiagonal3 A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [blockDiagonal3]
@[simp] theorem blockSum_apply_right_right (i : Fin m₂) (j : Fin n₂) : blockDiagonal3 A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [blockDiagonal3]
end D

section Auxiliary15
variable {R : Type} [CommRing R] {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
theorem matrix_ext_finSum_blocks {M N : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R}
    (h1 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = N (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))
    (h2 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = N (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))
    (h3 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = N (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))
    (h4 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = N (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)) : M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem blockSum_mul2 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (A' : Matrix (Fin n₁) (Fin p₁) R) (B' : Matrix (Fin n₂) (Fin p₂) R) :
    blockDiagonal3 A B * blockDiagonal3 A' B' = blockDiagonal3 (A * A') (B * B') := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem blockSum_sub (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    blockDiagonal3 A B - blockDiagonal3 A' B' = blockDiagonal3 (A - A') (B - B') := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp
theorem blockSum_add (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    blockDiagonal3 A B + blockDiagonal3 A' B' = blockDiagonal3 (A + A') (B + B') := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp
theorem blockSum_neg (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    -blockDiagonal3 A B = blockDiagonal3 (-A) (-B) := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp
theorem blockSum_smul2 (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • blockDiagonal3 A B = blockDiagonal3 (c • A) (c • B) := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp
theorem blockSum_transpose (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (blockDiagonal3 A B)ᵀ = blockDiagonal3 Aᵀ Bᵀ := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp
theorem blockSum_one2 : (blockDiagonal3 (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R)) = 1 := by
  simp [blockDiagonal3, fromBlocks_one]
theorem blockSum_map {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (A : Matrix (Fin m₁) (Fin n₁) R)
    (B : Matrix (Fin m₂) (Fin n₂) R) : (blockDiagonal3 A B).map f = blockDiagonal3 (A.map f) (B.map f) := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp [hf]
end Auxiliary15

section Estimates20
variable {K : Type} [Field K] {m₁ m₂ : ℕ}
theorem blockSum_inv (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₂) (Fin m₂) K) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (blockDiagonal3 A B)⁻¹ = blockDiagonal3 A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [blockSum_mul2, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, blockSum_one2]
end Estimates20

end MixedShimura2.LT.BlockSum
