/- Reading edition
Proves that adapted complex structures on two mixed Siegel points combine to one on their
block sum, via eigenvector bookkeeping for block-diagonal matrices and standard basis
vectors on sum types.
-/

import P.MixedShimura.B.BoxCommutatorIndexFormulas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LT.BlockSum
open Matrix Complex Siegel2

variable {g₁ r₁ g r : ℕ}

def symplecticPairEquiv (g₁ r₁ g r : ℕ) : SymplecticIndex (g₁ + r₁) ⊕ SymplecticIndex (g + r) ≃ SymplecticIndex ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((blockIndexEquiv g₁ r₁ g r).sumCongr (blockIndexEquiv g₁ r₁ g r))

theorem symplecticBlockSum_eq_reindex_pair {R : Type} [Zero R] (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) :
    left_auxiliary_condition_proof A B = reindex (symplecticPairEquiv g₁ r₁ g r) (symplecticPairEquiv g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

@[simp] theorem pairEquiv_inl_inl (a : Fin (g₁ + r₁)) :
    symplecticPairEquiv g₁ r₁ g r (.inl (.inl a)) = .inl (blockIndexEquiv g₁ r₁ g r (.inl a)) := by
  simp [symplecticPairEquiv, Equiv.sumSumSumComm]
@[simp] theorem pairEquiv_inl_inr (a : Fin (g₁ + r₁)) :
    symplecticPairEquiv g₁ r₁ g r (.inl (.inr a)) = .inr (blockIndexEquiv g₁ r₁ g r (.inl a)) := by
  simp [symplecticPairEquiv, Equiv.sumSumSumComm]
@[simp] theorem pairEquiv_inr_inl (b : Fin (g + r)) :
    symplecticPairEquiv g₁ r₁ g r (.inr (.inl b)) = .inl (blockIndexEquiv g₁ r₁ g r (.inr b)) := by
  simp [symplecticPairEquiv, Equiv.sumSumSumComm]
@[simp] theorem pairEquiv_inr_inr (b : Fin (g + r)) :
    symplecticPairEquiv g₁ r₁ g r (.inr (.inr b)) = .inr (blockIndexEquiv g₁ r₁ g r (.inr b)) := by
  simp [symplecticPairEquiv, Equiv.sumSumSumComm]

theorem fromRows_siegelBlockSum_one (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) :
    fromRows (reindexedBlockDiagonal s T) (1 : CoordinateFamily ((g₁ + g) + (r₁ + r))) =
      reindex (symplecticPairEquiv g₁ r₁ g r) (blockIndexEquiv g₁ r₁ g r)
        (fromBlocks (fromRows s (1 : CoordinateFamily (g₁ + r₁))) 0 0 (fromRows T (1 : CoordinateFamily (g + r)))) := by
  ext p c
  obtain ⟨q, rfl⟩ := (symplecticPairEquiv g₁ r₁ g r).surjective p
  obtain ⟨d, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective c
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases q with (a | a) | (b | b) <;> rcases d with d | d <;>
    simp [siegelBlockSum_apply_boxComm, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_apply]

theorem symplecticBlockSum_eigen_fromRows {A : MatrixFamily (g₁ + r₁) ℂ} {B : MatrixFamily (g + r) ℂ} {s : CoordinateFamily (g₁ + r₁)} {T : CoordinateFamily (g + r)}
    (hA : A * fromRows s (1 : CoordinateFamily (g₁ + r₁)) = I • fromRows s (1 : CoordinateFamily (g₁ + r₁)))
    (hB : B * fromRows T (1 : CoordinateFamily (g + r)) = I • fromRows T (1 : CoordinateFamily (g + r))) :
    left_auxiliary_condition_proof A B * fromRows (reindexedBlockDiagonal s T) (1 : CoordinateFamily ((g₁ + g) + (r₁ + r))) =
      I • fromRows (reindexedBlockDiagonal s T) (1 : CoordinateFamily ((g₁ + g) + (r₁ + r))) := by
  rw [fromRows_siegelBlockSum_one, symplecticBlockSum_eq_reindex_pair, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB]
  have hfb : (fromBlocks (I • fromRows s (1 : CoordinateFamily (g₁ + r₁))) 0 0 (I • fromRows T (1 : CoordinateFamily (g + r))) :
      Matrix (SymplecticIndex (g₁ + r₁) ⊕ SymplecticIndex (g + r)) (Fin (g₁ + r₁) ⊕ Fin (g + r)) ℂ) =
      I • fromBlocks (fromRows s (1 : CoordinateFamily (g₁ + r₁))) 0 0 (fromRows T (1 : CoordinateFamily (g + r))) := by
    simp only [fromBlocks_smul, smul_zero]
  rw [hfb]
  rfl

theorem blockSum_mulVec_eigen {A : MatrixFamily (g₁ + r₁) ℂ} {B : MatrixFamily (g + r) ℂ} {μ : ℂ} {w : SymplecticIndex (g₁ + r₁) ⊕ SymplecticIndex (g + r) → ℂ}
    (h : fromBlocks A 0 0 B *ᵥ w = μ • w) :
    left_auxiliary_condition_proof A B *ᵥ (w ∘ (symplecticPairEquiv g₁ r₁ g r).symm) = μ • (w ∘ (symplecticPairEquiv g₁ r₁ g r).symm) := by
  rw [symplecticBlockSum_eq_reindex_pair, reindex_apply, submatrix_mulVec_equiv]
  have hw : (w ∘ ⇑(symplecticPairEquiv g₁ r₁ g r).symm) ∘ ⇑(symplecticPairEquiv g₁ r₁ g r).symm.symm = w := by
    funext x; simp
  rw [hw, h]
  rfl

theorem fromBlocks_mulVec_inl {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim u (0 : n → ℂ) = Sum.elim (A *ᵥ u) (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem fromBlocks_mulVec_inr {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : n → ℂ) :
    fromBlocks A 0 0 B *ᵥ Sum.elim (0 : m → ℂ) u = Sum.elim (0 : m → ℂ) (B *ᵥ u) := by
  ext x; rcases x with x | x <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]
theorem sumElim_smul_left {m n : Type} (μ : ℂ) (u : m → ℂ) : Sum.elim (μ • u) (0 : n → ℂ) = μ • Sum.elim u (0 : n → ℂ) := by
  ext x; rcases x with x | x <;> simp
theorem sumElim_smul_right {m n : Type} (μ : ℂ) (u : n → ℂ) : Sum.elim (0 : m → ℂ) (μ • u) = μ • Sum.elim (0 : m → ℂ) u := by
  ext x; rcases x with x | x <;> simp

theorem star_column_fromRows_siegelBlockSum (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (d : Fin (g₁ + r₁) ⊕ Fin (g + r)) :
    (star fun a => fromRows (reindexedBlockDiagonal s T) (1 : CoordinateFamily ((g₁ + g) + (r₁ + r))) a (blockIndexEquiv g₁ r₁ g r d)) =
      (star fun k => fromBlocks (fromRows s (1 : CoordinateFamily (g₁ + r₁))) 0 0 (fromRows T (1 : CoordinateFamily (g + r))) k d) ∘
        (symplecticPairEquiv g₁ r₁ g r).symm := by
  funext a
  simp [fromRows_siegelBlockSum_one, reindex_apply]

theorem star_column_fromBlocks_inl {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : a) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inl d)) = Sum.elim (star fun k => X k d) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp
theorem star_column_fromBlocks_inr {m n a b : Type} (X : Matrix m a ℂ) (Y : Matrix n b ℂ) (d : b) :
    (star fun k => fromBlocks X 0 0 Y k (Sum.inr d)) = Sum.elim (0 : m → ℂ) (star fun k => Y k d) := by
  funext k; rcases k with k | k <;> simp

theorem piSingle_equiv {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (k : α) :
    (Pi.single (e k) (1 : ℂ) : β → ℂ) = (Pi.single k (1 : ℂ) : α → ℂ) ∘ e.symm := by
  funext x; simp [Pi.single_apply, Equiv.symm_apply_eq]
theorem piSingle_inl {m n : Type} [DecidableEq m] [DecidableEq n] (x : m) :
    (Pi.single (Sum.inl x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (Pi.single x (1 : ℂ)) (0 : n → ℂ) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]
theorem piSingle_inr {m n : Type} [DecidableEq m] [DecidableEq n] (x : n) :
    (Pi.single (Sum.inr x) (1 : ℂ) : m ⊕ n → ℂ) = Sum.elim (0 : m → ℂ) (Pi.single x (1 : ℂ)) := by
  funext k; rcases k with k | k <;> simp [Pi.single_apply]

theorem adaptedComplexStructure_blockSum {s : CoordinateFamily (g₁ + r₁)} {T : CoordinateFamily (g + r)} {A : MatrixFamily (g₁ + r₁) ℂ} {B : MatrixFamily (g + r) ℂ}
    (hA : IsAdaptedComplexStructure s A) (hB : IsAdaptedComplexStructure T B) : IsAdaptedComplexStructure (reindexedBlockDiagonal s T) (left_auxiliary_condition_proof A B) := by
  refine ⟨symplecticBlockSum_eigen_fromRows hA.1 hB.1, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left one_le_I_two =>
      rw [← boxComm_inl_castAdd (r := r), star_column_fromRows_siegelBlockSum, star_column_fromBlocks_inl]
      exact blockSum_mulVec_eigen (by rw [fromBlocks_mulVec_inl, hA.2.1 one_le_I_two, sumElim_smul_left])
    | right alpha_add_three_le_two_pow_I_two =>
      rw [← boxComm_inr_castAdd (r₁ := r₁), star_column_fromRows_siegelBlockSum, star_column_fromBlocks_inr]
      exact blockSum_mulVec_eigen (by rw [fromBlocks_mulVec_inr, hB.2.1 alpha_add_three_le_two_pow_I_two, sumElim_smul_right])
  · intro j
    induction j using Fin.addCases with
    | left hFirstCond =>
      have h3 := hA.2.2 hFirstCond
      simp only [low] at h3 ⊢
      rw [← boxComm_inl_natAdd (g := g), ← pairEquiv_inl_inl (g := g) (r := r), piSingle_equiv, piSingle_inl]
      exact blockSum_mulVec_eigen (by rw [fromBlocks_mulVec_inl, h3, sumElim_smul_left])
    | right hSum8 =>
      have h3 := hB.2.2 hSum8
      simp only [low] at h3 ⊢
      rw [← boxComm_inr_natAdd (g₁ := g₁), ← pairEquiv_inr_inl (g₁ := g₁) (r₁ := r₁), piSingle_equiv, piSingle_inr]
      exact blockSum_mulVec_eigen (by rw [fromBlocks_mulVec_inr, h3, sumElim_smul_right])

theorem complexStructure_siegelBlockSum_of_mem (h4 : ComplexStructureEquivariance) {s : CoordinateFamily (g₁ + r₁)} {T : CoordinateFamily (g + r)} (hs : s ∈ siegelBlockMatrices g₁ r₁) (hT : T ∈ siegelBlockMatrices g r)
    (hX : reindexedBlockDiagonal s T ∈ siegelBlockMatrices (g₁ + g) (r₁ + r)) : inducedMap (reindexedBlockDiagonal s T) = left_auxiliary_condition_proof (inducedMap s) (inducedMap T) := by
  have hA : IsAdaptedComplexStructure s (inducedMap s) := ((h4 g₁ r₁ s hs).2.1 _).2 rfl
  have hB : IsAdaptedComplexStructure T (inducedMap T) := ((h4 g r T hT).2.1 _).2 rfl
  exact (((h4 (g₁ + g) (r₁ + r) (reindexedBlockDiagonal s T) hX).2.1 _).1 (adaptedComplexStructure_blockSum hA hB)).symm

end MixedShimura2.LT.BlockSum
