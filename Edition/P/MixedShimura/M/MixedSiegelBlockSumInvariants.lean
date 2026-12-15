/- Reading edition
Shows that the block sum of two mixed Siegel points decomposes coordinatewise, preserving
symmetry, positive definiteness, membership, reduction conditions, and the extracted
abelian, central and lower coordinate blocks.
-/

import P.MixedShimura.B.BlockDiagonalMatrixSumAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LT.BlockSum
open Matrix Complex Siegel2

variable {g₁ r₁ g r : ℕ}

theorem siegelBlockSum_apply (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (x y) :
    reindexedBlockDiagonal s T x y = fromBlocks s 0 0 T ((blockIndexEquiv g₁ r₁ g r).symm x) ((blockIndexEquiv g₁ r₁ g r).symm y) := by
  simp [reindexedBlockDiagonal, reindex_apply]
@[simp] theorem boxComm_symm_first_top (i : Fin g₁) : (blockIndexEquiv g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.castAdd g i)) = .inl (Fin.castAdd r₁ i) := by
  rw [Equiv.symm_apply_eq, boxComm_inl_castAdd]
@[simp] theorem boxComm_symm_first_low (j : Fin r₁) : (blockIndexEquiv g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = .inl (Fin.natAdd g₁ j) := by
  rw [Equiv.symm_apply_eq, boxComm_inl_natAdd]
@[simp] theorem boxComm_symm_second_top (i : Fin g) : (blockIndexEquiv g₁ r₁ g r).symm (Fin.castAdd (r₁ + r) (Fin.natAdd g₁ i)) = .inr (Fin.castAdd r i) := by
  rw [Equiv.symm_apply_eq, boxComm_inr_castAdd]
@[simp] theorem boxComm_symm_second_low (j : Fin r) : (blockIndexEquiv g₁ r₁ g r).symm (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = .inr (Fin.natAdd g j) := by
  rw [Equiv.symm_apply_eq, boxComm_inr_natAdd]

theorem tau_siegelBlockSum (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) : tau2 (reindexedBlockDiagonal s T) = blockDiagonal3 (tau2 s) (tau2 T) := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp [tau2, siegelBlockSum_apply]
theorem traceCenter_siegelBlockSum (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) : traceOrthogonalCenter (reindexedBlockDiagonal s T) = blockDiagonal3 (traceOrthogonalCenter s) (traceOrthogonalCenter T) := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp [traceOrthogonalCenter, siegelBlockSum_apply]
theorem lowerSubmatrix_siegelBlockSum (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) :
    (reindexedBlockDiagonal s T).submatrix (Fin.natAdd (g₁ + g)) (Fin.natAdd (g₁ + g)) =
      blockDiagonal3 (s.submatrix (Fin.natAdd g₁) (Fin.natAdd g₁)) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  apply matrix_ext_finSum_blocks <;> intro i j <;> simp [siegelBlockSum_apply]
theorem siegelBlockSum_transpose (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) : (reindexedBlockDiagonal s T)ᵀ = reindexedBlockDiagonal sᵀ Tᵀ := by
  ext x y; simp only [transpose_apply, siegelBlockSum_apply]
  rcases (blockIndexEquiv g₁ r₁ g r).symm x with a | a <;> rcases (blockIndexEquiv g₁ r₁ g r).symm y with b | b <;> simp
theorem pair_injective {s s' : CoordinateFamily (g₁ + r₁)} {T T' : CoordinateFamily (g + r)} (h : reindexedBlockDiagonal s T = reindexedBlockDiagonal s' T') : s = s' ∧ T = T' := by
  constructor
  · ext a b; have := congrFun (congrFun h (blockIndexEquiv g₁ r₁ g r (.inl a))) (blockIndexEquiv g₁ r₁ g r (.inl b))
    simpa [siegelBlockSum_apply] using this
  · ext a b; have := congrFun (congrFun h (blockIndexEquiv g₁ r₁ g r (.inr a))) (blockIndexEquiv g₁ r₁ g r (.inr b))
    simpa [siegelBlockSum_apply] using this


section PD
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem quadForm_nonneg_of_posDef {k : Type} [Fintype k] {M : Matrix k k ℝ} (hM : M.PosDef) (v : k → ℝ) : 0 ≤ star v ⬝ᵥ M *ᵥ v := by
  by_cases hWitness : v = 0
  · simp [hWitness]
  · exact le_of_lt (hM.dotProduct_mulVec_pos hWitness)
theorem fromBlocks_diag_posDef2 {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  have e : star x ⬝ᵥ fromBlocks A 0 0 B *ᵥ x =
      star (fun a => x (Sum.inl a)) ⬝ᵥ A *ᵥ (fun a => x (Sum.inl a)) + star (fun a => x (Sum.inr a)) ⬝ᵥ B *ᵥ (fun a => x (Sum.inr a)) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, mulVec]
  rw [e]
  by_cases hu : (fun a => x (Sum.inl a)) = 0
  · have hWitness : (fun a => x (Sum.inr a)) ≠ 0 := by
      intro hWitness; apply hx; funext c; rcases c with a | a
      · exact congrFun hu a
      · exact congrFun hWitness a
    have := hB.dotProduct_mulVec_pos hWitness; have := quadForm_nonneg_of_posDef hA (fun a => x (Sum.inl a)); linarith
  · have := hA.dotProduct_mulVec_pos hu; have := quadForm_nonneg_of_posDef hB (fun a => x (Sum.inr a)); linarith
end PD

section HeightBounds6
variable {m₁ m₂ : ℕ}
theorem blockSum_injective2 {R : Type} [Zero R] {n₁ n₂ : ℕ} {A A' : Matrix (Fin m₁) (Fin n₁) R} {B B' : Matrix (Fin m₂) (Fin n₂) R}
    (h : blockDiagonal3 A B = blockDiagonal3 A' B') : A = A' ∧ B = B' := by
  constructor
  · ext i j; have := congrFun (congrFun h (Fin.castAdd m₂ i)) (Fin.castAdd n₂ j); simpa using this
  · ext i j; have := congrFun (congrFun h (Fin.natAdd m₁ i)) (Fin.natAdd n₁ j); simpa using this
theorem blockSum_posDef_iff (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (blockDiagonal3 A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    have e1 : (blockDiagonal3 A B).submatrix (Fin.castAdd m₂) (Fin.castAdd m₂) = A := by ext i j; simp
    have e2 : (blockDiagonal3 A B).submatrix (Fin.natAdd m₁) (Fin.natAdd m₁) = B := by ext i j; simp
    exact ⟨e1 ▸ h.submatrix (Fin.castAdd_injective _ _), e2 ▸ h.submatrix (Fin.natAdd_injective _ _)⟩
  · rintro ⟨hA, hB⟩
    have : blockDiagonal3 A B = (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      simp [blockDiagonal3, reindex_apply]
    rw [this]; exact (fromBlocks_diag_posDef2 hA hB).submatrix finSumFinEquiv.symm.injective
theorem blockSum_isSymm_iff {R : Type} [CommRing R] (A : Matrix (Fin m₁) (Fin m₁) R) (B : Matrix (Fin m₂) (Fin m₂) R) :
    (blockDiagonal3 A B).IsSymm ↔ A.IsSymm ∧ B.IsSymm := by
  constructor
  · intro h
    have : blockDiagonal3 Aᵀ Bᵀ = blockDiagonal3 A B := by
      rw [← h.eq]; apply matrix_ext_finSum_blocks <;> intro i j <;> simp
    exact ⟨(blockSum_injective2 this).1, (blockSum_injective2 this).2⟩
  · rintro ⟨hA, hB⟩
    show (blockDiagonal3 A B)ᵀ = blockDiagonal3 A B
    apply matrix_ext_finSum_blocks <;> intro i j <;> simp [hA.apply, hB.apply]
end HeightBounds6

variable {g₁ r₁ g r : ℕ}
theorem siegelBlockSum_isSymm_iff (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) : (reindexedBlockDiagonal s T).IsSymm ↔ s.IsSymm ∧ T.IsSymm := by
  constructor
  · intro h
    have := pair_injective (h.eq.symm.trans (siegelBlockSum_transpose s T)).symm
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    show (reindexedBlockDiagonal s T)ᵀ = reindexedBlockDiagonal s T
    rw [siegelBlockSum_transpose, h1.eq, h2.eq]

theorem siegelBlockSum_mem_mixed_iff (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) :
    reindexedBlockDiagonal s T ∈ siegelBlockMatrices (g₁ + g) (r₁ + r) ↔ s ∈ siegelBlockMatrices g₁ r₁ ∧ T ∈ siegelBlockMatrices g r := by
  have e : (reindexedBlockDiagonal s T).submatrix (Fin.castAdd (r₁ + r)) (Fin.castAdd (r₁ + r)) = blockDiagonal3 (tau2 s) (tau2 T) := tau_siegelBlockSum s T
  simp only [siegelBlockMatrices, Set.mem_setOf_eq, siegelProof]
  rw [e, blockSum_map _ (by simp), blockSum_posDef_iff, blockSum_isSymm_iff, siegelBlockSum_isSymm_iff]
  simp only [tau2]
  tauto


section Indices
variable {g₁ r₁ g r : ℕ}
theorem blockSum_quadForm_split {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ) (B : Matrix (Fin m₂) (Fin m₂) ℝ) (x : Fin (m₁ + m₂) → ℝ) :
    x ⬝ᵥ blockDiagonal3 A B *ᵥ x = (fun i => x (Fin.castAdd m₂ i)) ⬝ᵥ A *ᵥ (fun i => x (Fin.castAdd m₂ i)) +
      (fun i => x (Fin.natAdd m₁ i)) ⬝ᵥ B *ᵥ (fun i => x (Fin.natAdd m₁ i)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_add]

theorem isUnit_det_im_of_mem_siegel {k : ℕ} {τ : CoordinateFamily k} (h : τ ∈ siegelProof k) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 (ne_of_gt h.2.det_pos)

theorem lowerUnit_siegelBlockSum {s : CoordinateFamily (g₁ + r₁)} {T : CoordinateFamily (g + r)} (hs : s ∈ siegelBlockMatrices g₁ r₁) (hT : T ∈ siegelBlockMatrices g r) :
    lowerUnit (reindexedBlockDiagonal s T) = fromRows (blockDiagonal3 (lowerUnit s).toRows₁ (lowerUnit T).toRows₁) (blockDiagonal3 (lowerUnit s).toRows₂ (lowerUnit T).toRows₂) := by
  have h1 : IsUnit ((tau2 s).map im).det := isUnit_det_im_of_mem_siegel hs.2
  have h2 : IsUnit ((tau2 T).map im).det := isUnit_det_im_of_mem_siegel hT.2
  simp only [lowerUnit, tau_siegelBlockSum, traceCenter_siegelBlockSum, blockSum_map _ Complex.zero_re, blockSum_map _ Complex.zero_im, blockSum_inv _ _ h1 h2, blockSum_mul2,
    blockSum_sub, blockSum_neg, toRows₁_fromRows, toRows₂_fromRows]

theorem subspaceBlock_siegelBlockSum {s : CoordinateFamily (g₁ + r₁)} {T : CoordinateFamily (g + r)} (hs : s ∈ siegelBlockMatrices g₁ r₁) (hT : T ∈ siegelBlockMatrices g r) :
    hSignSq (reindexedBlockDiagonal s T) = blockDiagonal3 (hSignSq s) (hSignSq T) := by
  have e : (lowerUnit (reindexedBlockDiagonal s T)).toRows₂ = blockDiagonal3 (lowerUnit s).toRows₂ (lowerUnit T).toRows₂ := by rw [lowerUnit_siegelBlockSum hs hT, toRows₂_fromRows]
  simp only [hSignSq, e, local_rules, blockSum_map _ Complex.ofReal_zero, blockSum_transpose, traceCenter_siegelBlockSum, blockSum_mul2, blockSum_add, blockSum_smul2, lowerSubmatrix_siegelBlockSum]

theorem latticeBound_blockSum {m₁ m₂ : ℕ} {c : ℝ} {τ₁ : CoordinateFamily m₁} {τ₂ : CoordinateFamily m₂} (h1 : IsReduced3 c τ₁) (h2 : IsReduced3 c τ₂)
    (h : blockDiagonal3 τ₁ τ₂ ∈ siegelProof (m₁ + m₂)) : IsReduced3 c (blockDiagonal3 τ₁ τ₂) := by
  have p1 : ∀ i, 0 < (τ₁ i i).im := fun i => by simpa using h1.1.2.diag_pos (i := i)
  have p2 : ∀ i, 0 < (τ₂ i i).im := fun i => by simpa using h2.1.2.diag_pos (i := i)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h1.2.1 i
    · simpa using h2.2.1 i
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.1 i j
    · simpa using (p1 i).le
    · simpa using (p2 i).le
    · simpa using h2.2.2.1 i j
  · intro x
    rw [blockSum_map _ Complex.zero_im, blockSum_quadForm_split, Fin.sum_univ_add]
    have a1 := h1.2.2.2.1 (fun i => x (Fin.castAdd m₂ i))
    have a2 := h2.2.2.2.1 (fun i => x (Fin.natAdd m₁ i))
    simp only [blockSum_apply_left_left, blockSum_apply_right_right]
    linarith [mul_add c (∑ i, (τ₁ i i).im * x (Fin.castAdd m₂ i) ^ 2) (∑ i, (τ₂ i i).im * x (Fin.natAdd m₁ i) ^ 2)]
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using h1.2.2.2.2 i j
    · norm_num
    · norm_num
    · simpa using h2.2.2.2.2 i j

theorem reducedMixed_siegelBlockSum (c : ℝ) (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (hs : IsReducedMixedPoint c s) (hT : IsReducedMixedPoint c T) :
    IsReducedMixedPoint c (reindexedBlockDiagonal s T) := by
  have hm : reindexedBlockDiagonal s T ∈ siegelBlockMatrices (g₁ + g) (r₁ + r) := (siegelBlockSum_mem_mixed_iff s T).2 ⟨hs.1, hT.1⟩
  refine ⟨hm, ?_, ?_, ?_⟩
  · rw [tau_siegelBlockSum]; exact latticeBound_blockSum hs.2.1 hT.2.1 (tau_siegelBlockSum s T ▸ hm.2)
  · rw [lowerUnit_siegelBlockSum hs.1 hT.1]
    intro i j
    rcases i with i | i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [toRows₁] using hs.2.2.1 (.inl i) j
    · simp
    · simp
    · simpa [toRows₁] using hT.2.2.1 (.inl i) j
    · simpa [toRows₂] using hs.2.2.1 (.inr i) j
    · simp
    · simp
    · simpa [toRows₂] using hT.2.2.1 (.inr i) j
  · rw [subspaceBlock_siegelBlockSum hs.1 hT.1]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hs.2.2.2 i j
    · simp
    · simp
    · simpa using hT.2.2.2 i j
end Indices

end MixedShimura2.LT.BlockSum
