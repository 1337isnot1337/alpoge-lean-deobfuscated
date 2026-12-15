/- Reading edition
Builds the index equivalence that interleaves two symplectic index sets and proves that
block sums of symplectic matrices stay symplectic, fix low vectors, and act compatibly on
block sums of mixed Siegel points.
-/

import P.MixedShimura.B.BoxCommutatorIndexFormulas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LT.BlockSum
open Matrix Complex Siegel2

variable {g₁ r₁ g r : ℕ}

def symplecticSumEquiv (g₁ r₁ g r : ℕ) : SymplecticIndex (g₁ + r₁) ⊕ SymplecticIndex (g + r) ≃ SymplecticIndex ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((blockIndexEquiv g₁ r₁ g r).sumCongr (blockIndexEquiv g₁ r₁ g r))

theorem symplecticBlockSum_eq_reindex {R : Type} [Zero R] (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) :
    left_auxiliary_condition_proof A B = reindex (symplecticSumEquiv g₁ r₁ g r) (symplecticSumEquiv g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

theorem symplecticBlockSum_apply_equiv {R : Type} [Zero R] (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) (u v) :
    left_auxiliary_condition_proof A B (symplecticSumEquiv g₁ r₁ g r u) (symplecticSumEquiv g₁ r₁ g r v) = fromBlocks A 0 0 B u v := by
  simp [symplecticBlockSum_eq_reindex, reindex_apply]

theorem sumEquiv_inl_inl (a : Fin (g₁ + r₁)) : symplecticSumEquiv g₁ r₁ g r (.inl (.inl a)) = .inl (blockIndexEquiv g₁ r₁ g r (.inl a)) := by
  simp [symplecticSumEquiv, Equiv.sumSumSumComm]
theorem sumEquiv_inl_inr (a : Fin (g₁ + r₁)) : symplecticSumEquiv g₁ r₁ g r (.inl (.inr a)) = .inr (blockIndexEquiv g₁ r₁ g r (.inl a)) := by
  simp [symplecticSumEquiv, Equiv.sumSumSumComm]
theorem sumEquiv_inr_inl (b : Fin (g + r)) : symplecticSumEquiv g₁ r₁ g r (.inr (.inl b)) = .inl (blockIndexEquiv g₁ r₁ g r (.inr b)) := by
  simp [symplecticSumEquiv, Equiv.sumSumSumComm]
theorem sumEquiv_inr_inr (b : Fin (g + r)) : symplecticSumEquiv g₁ r₁ g r (.inr (.inr b)) = .inr (blockIndexEquiv g₁ r₁ g r (.inr b)) := by
  simp [symplecticSumEquiv, Equiv.sumSumSumComm]

theorem symplecticBlockSum_mul {R : Type} [Semiring R] (A A' : MatrixFamily (g₁ + r₁) R) (B B' : MatrixFamily (g + r) R) :
    left_auxiliary_condition_proof A B * left_auxiliary_condition_proof A' B' = left_auxiliary_condition_proof (A * A') (B * B') := by
  rw [symplecticBlockSum_eq_reindex, symplecticBlockSum_eq_reindex, symplecticBlockSum_eq_reindex, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem symplecticBlockSum_transpose {R : Type} [Zero R] (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) :
    (left_auxiliary_condition_proof A B)ᵀ = left_auxiliary_condition_proof Aᵀ Bᵀ := by
  rw [symplecticBlockSum_eq_reindex, symplecticBlockSum_eq_reindex, transpose_reindex, fromBlocks_transpose]
  simp

theorem symplecticBlockSum_map {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : MatrixFamily (g₁ + r₁) R) (B : MatrixFamily (g + r) R) : (left_auxiliary_condition_proof A B).map f = left_auxiliary_condition_proof (A.map f) (B.map f) := by
  ext x y
  obtain ⟨u, rfl⟩ := (symplecticSumEquiv g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (symplecticSumEquiv g₁ r₁ g r).surjective y
  simp only [map_apply, symplecticBlockSum_apply_equiv]
  rcases u with u | u <;> rcases v with v | v <;> simp [hf]

theorem J_eq_symplecticBlockSum : (J (Fin ((g₁ + g) + (r₁ + r))) ℤ) = left_auxiliary_condition_proof (J (Fin (g₁ + r₁)) ℤ) (J (Fin (g + r)) ℤ) := by
  ext x y
  obtain ⟨u, rfl⟩ := (symplecticSumEquiv g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (symplecticSumEquiv g₁ r₁ g r).surjective y
  rw [symplecticBlockSum_apply_equiv]
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [sumEquiv_inl_inl, sumEquiv_inl_inr, sumEquiv_inr_inl, sumEquiv_inr_inr, Matrix.J, one_apply, (blockIndexEquiv g₁ r₁ g r).injective.eq_iff]

theorem symplecticBlockSum_mem_symplecticGroup (γ₁ : SubFamily (g₁ + r₁)) (γ : SubFamily (g + r)) :
    left_auxiliary_condition_proof γ₁.1 γ.1 ∈ symplecticGroup (Fin ((g₁ + g) + (r₁ + r))) ℤ := by
  rw [SymplecticGroup.mem_iff, J_eq_symplecticBlockSum (g₁ := g₁) (r₁ := r₁) (g := g) (r := r), symplecticBlockSum_transpose, symplecticBlockSum_mul,
    symplecticBlockSum_mul, SymplecticGroup.mem_iff.1 γ₁.2, SymplecticGroup.mem_iff.1 γ.2]

theorem col_eq_single_of_fixes_low {g r : ℕ} (γ : MatrixFamily (g + r) ℤ) (hγ : ∀ j, γ *ᵥ low ℤ g j = low ℤ g j) (j : Fin r) (y) :
    γ y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then 1 else 0 := by
  have := congrFun (hγ j) y
  simpa [mulVec, dotProduct, low, Pi.single_apply] using this

theorem symplecticBlockSum_fixes_low (γ₁ : SubFamily (g₁ + r₁)) (γ : SubFamily (g + r)) (h₁ : FixesLowVectors γ₁) (h : FixesLowVectors γ) (j : Fin (r₁ + r)) :
    left_auxiliary_condition_proof γ₁.1 γ.1 *ᵥ low ℤ (g₁ + g) j = low ℤ (g₁ + g) j := by
  ext x
  obtain ⟨u, rfl⟩ := (symplecticSumEquiv g₁ r₁ g r).surjective x
  have hc : ∀ k, (left_auxiliary_condition_proof γ₁.1 γ.1 *ᵥ Pi.single k 1) (symplecticSumEquiv g₁ r₁ g r u) = left_auxiliary_condition_proof γ₁.1 γ.1 (symplecticSumEquiv g₁ r₁ g r u) k := by
    intro k; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [low]
  induction j using Fin.addCases with
  | left j₁ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.castAdd r j₁)) : SymplecticIndex ((g₁ + g) + (r₁ + r))) =
        symplecticSumEquiv g₁ r₁ g r (.inl (.inl (Fin.natAdd g₁ j₁))) := by rw [sumEquiv_inl_inl, boxComm_inl_natAdd]
    rw [hk, hc, symplecticBlockSum_apply_equiv]; simp only [Pi.single_apply, (symplecticSumEquiv g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simpa using col_eq_single_of_fixes_low γ₁.1 h₁ j₁ y
    · simp
  | right j₂ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j₂)) : SymplecticIndex ((g₁ + g) + (r₁ + r))) =
        symplecticSumEquiv g₁ r₁ g r (.inr (.inl (Fin.natAdd g j₂))) := by rw [sumEquiv_inr_inl, boxComm_inr_natAdd]
    rw [hk, hc, symplecticBlockSum_apply_equiv]; simp only [Pi.single_apply, (symplecticSumEquiv g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simp
    · simpa using col_eq_single_of_fixes_low γ.1 h j₂ y

theorem symplecticBlockSum_toBlocks (M : MatrixFamily (g₁ + r₁) ℂ) (N : MatrixFamily (g + r) ℂ) :
    (left_auxiliary_condition_proof M N).toBlocks₁₁ = reindexedBlockDiagonal M.toBlocks₁₁ N.toBlocks₁₁ ∧ (left_auxiliary_condition_proof M N).toBlocks₁₂ = reindexedBlockDiagonal M.toBlocks₁₂ N.toBlocks₁₂ ∧
    (left_auxiliary_condition_proof M N).toBlocks₂₁ = reindexedBlockDiagonal M.toBlocks₂₁ N.toBlocks₂₁ ∧ (left_auxiliary_condition_proof M N).toBlocks₂₂ = reindexedBlockDiagonal M.toBlocks₂₂ N.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨a, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective x
    obtain ⟨b, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective y
    rw [siegelBlockSum_apply_boxComm]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [← sumEquiv_inl_inl, ← sumEquiv_inl_inr, ← sumEquiv_inr_inl, ← sumEquiv_inr_inr, symplecticBlockSum_apply_equiv] <;> simp

theorem siegelBlockSum_eq_reindex (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) :
    reindexedBlockDiagonal s T = reindex (blockIndexEquiv g₁ r₁ g r) (blockIndexEquiv g₁ r₁ g r) (fromBlocks s 0 0 T) := rfl

theorem siegelBlockSum_mul (A A' : CoordinateFamily (g₁ + r₁)) (B B' : CoordinateFamily (g + r)) : reindexedBlockDiagonal A B * reindexedBlockDiagonal A' B' = reindexedBlockDiagonal (A * A') (B * B') := by
  rw [siegelBlockSum_eq_reindex, siegelBlockSum_eq_reindex, siegelBlockSum_eq_reindex, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem siegelBlockSum_add (A A' : CoordinateFamily (g₁ + r₁)) (B B' : CoordinateFamily (g + r)) : reindexedBlockDiagonal A B + reindexedBlockDiagonal A' B' = reindexedBlockDiagonal (A + A') (B + B') := by
  ext x y
  obtain ⟨a, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective x
  obtain ⟨b, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective y
  simp only [Matrix.add_apply, siegelBlockSum_apply_boxComm]
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem siegelBlockSum_one : reindexedBlockDiagonal (1 : CoordinateFamily (g₁ + r₁)) (1 : CoordinateFamily (g + r)) = 1 := by
  rw [siegelBlockSum_eq_reindex, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem siegelBlockSum_inv (A : CoordinateFamily (g₁ + r₁)) (B : CoordinateFamily (g + r)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (reindexedBlockDiagonal A B)⁻¹ = reindexedBlockDiagonal A⁻¹ B⁻¹ := by
  apply inv_eq_left_inv
  rw [siegelBlockSum_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
    siegelBlockSum_one]

theorem den_symplecticBlockSum (γ₁ : MatrixFamily (g₁ + r₁) ℤ) (γ : MatrixFamily (g + r) ℤ) (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) :
    den (left_auxiliary_condition_proof γ₁ γ) (reindexedBlockDiagonal s T) = reindexedBlockDiagonal (den γ₁ s) (den γ T) := by
  simp only [den, symplecticBlockSum_map _ Int.cast_zero, (symplecticBlockSum_toBlocks _ _).2.2.1, (symplecticBlockSum_toBlocks _ _).2.2.2, siegelBlockSum_mul, siegelBlockSum_add]

theorem action_symplecticBlockSum (γ₁ : MatrixFamily (g₁ + r₁) ℤ) (γ : MatrixFamily (g + r) ℤ) (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r))
    (hs : (den γ₁ s).det ≠ 0) (hT : (den γ T).det ≠ 0) :
    act2 (left_auxiliary_condition_proof γ₁ γ) (reindexedBlockDiagonal s T) = reindexedBlockDiagonal (act2 γ₁ s) (act2 γ T) := by
  have hd := den_symplecticBlockSum γ₁ γ s T
  unfold act2
  rw [hd, siegelBlockSum_inv _ _ hs hT]
  simp only [symplecticBlockSum_map _ Int.cast_zero, (symplecticBlockSum_toBlocks _ _).1, (symplecticBlockSum_toBlocks _ _).2.1, siegelBlockSum_mul, siegelBlockSum_add]

theorem den_det_ne_zero_of_fixes_low (hL2 : Siegel2.GramDeterminantBounds) (h2 : JacobiGroupLiftStatement) (h3 : MixedCoordinateStatement) {g r : ℕ} (γ : SubFamily (g + r)) (hγ : FixesLowVectors γ)
    (T : CoordinateFamily (g + r)) (hT : T ∈ siegelBlockMatrices g r) : (den γ.1 T).det ≠ 0 := by
  rw [(h3 g r).2.2.1 γ hγ T]
  obtain ⟨_, γ₀, b, c, h0, _⟩ := (h2 g r).2.2.1 γ hγ
  rw [← h0]
  exact (((hL2 g).2.1 γ₀).2 (tau2 T) hT.2).1

theorem exists_blockSum_group_element (hL2 : Siegel2.GramDeterminantBounds) (h2 : JacobiGroupLiftStatement) (h3 : MixedCoordinateStatement) (γ₁ : SubFamily (g₁ + r₁)) (γ : SubFamily (g + r)) (h₁ : FixesLowVectors γ₁) (h : FixesLowVectors γ) :
    ∃ δ : SubFamily ((g₁ + g) + (r₁ + r)), FixesLowVectors δ ∧ δ.1 = left_auxiliary_condition_proof γ₁.1 γ.1 ∧
      ∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ T ∈ siegelBlockMatrices g r, act2 δ.1 (reindexedBlockDiagonal s T) = reindexedBlockDiagonal (act2 γ₁.1 s) (act2 γ.1 T) := by
  refine ⟨⟨left_auxiliary_condition_proof γ₁.1 γ.1, symplecticBlockSum_mem_symplecticGroup γ₁ γ⟩, fun j => symplecticBlockSum_fixes_low γ₁ γ h₁ h j, rfl, ?_⟩
  intro s hs T hT
  exact action_symplecticBlockSum _ _ _ _ (den_det_ne_zero_of_fixes_low hL2 h2 h3 γ₁ h₁ s hs) (den_det_ne_zero_of_fixes_low hL2 h2 h3 γ h T hT)

end MixedShimura2.LT.BlockSum
