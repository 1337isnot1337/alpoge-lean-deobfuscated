/- Reading edition
Proves that symmetric matrices with no common kernel span, together with their
commutator-type combinations, a space containing an invertible matrix in characteristic
zero.
-/

module
public import P.AbelianHeights.H.HeightBoundStatementCatalog
public import P.AbelianHeights.S.SymmetricPencilNondegenerate

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open Matrix ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.symmetricPencilNondegenerate

public theorem symmetricPencilNondegenerate_holds : symmetricPencilNondegenerate := by
  intro F τ _ _ _ k B hB hBProp
  classical
  haveI : Fintype τ := Fintype.ofFinite τ
  letI : LinearOrder τ := LinearOrder.lift' (Finite.equivFin τ) (Finite.equivFin τ).injective
  haveI : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  haveI : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨A, hAMem, hASpec⟩ : ∃ A ∈ Submodule.span F (Set.range B),
      ∀ A' ∈ Submodule.span F (Set.range B), A'.rank ≤ A.rank := by
    obtain ⟨A, hA, hr⟩ := Nat.findGreatest_spec (P := fun r => ∃ A ∈ Submodule.span F (Set.range B),
      A.rank = r) (Nat.zero_le k) ⟨0, zero_mem _, Matrix.rank_zero⟩
    refine ⟨A, hA, fun A' hA' => ?_⟩
    rw [hr]
    exact Nat.le_findGreatest (A'.rank_le_width) ⟨A', hA', rfl⟩
  obtain ⟨P, Q, hPQ, a, haSpec⟩ := exists_congr_diagonal (isSymm_of_mem_span hB hAMem)
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have hTransposeMul2 : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  let B' : τ → Matrix (Fin k) (Fin k) F := fun t => Pᵀ * B t * P
  have hB' : ∀ t, (B' t).IsSymm := fun t => by
    unfold Matrix.IsSymm
    simp only [B', transpose_mul, transpose_transpose, (hB t).eq, Matrix.mul_assoc]
  have hKerTrivial : ∀ x, (∀ t, B' t *ᵥ x = 0) → x = 0 := by
    intro x hx
    have h1 : P *ᵥ x = 0 := hBProp _ fun t => by
      have := congrArg (Qᵀ *ᵥ ·) (hx t)
      simpa [B', mulVec_mulVec, ← Matrix.mul_assoc, hTransposeMul2] using this
    rw [show x = Q *ᵥ (P *ᵥ x) by rw [mulVec_mulVec, hQP, one_mulVec], h1, mulVec_zero]
  have hdiag : diagonal a ∈ Submodule.span F (Set.range B') := by
    rw [← haSpec]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hAMem
    rw [← hc]
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, ?_⟩
    simp only [B', Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  have hPUnit : IsUnit P.det := by
    have := congrArg det hPQ
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one this)
  have hDetTransposeUnit : IsUnit Pᵀ.det := by rwa [det_transpose]
  have hr : ∀ X : Matrix (Fin k) (Fin k) F, (Pᵀ * X * P).rank = X.rank := fun X => by
    rw [rank_mul_eq_left_of_isUnit_det P _ hPUnit, rank_mul_eq_right_of_isUnit_det Pᵀ X hDetTransposeUnit]
  have hrank : ∀ t (s : F), (diagonal a + s • B' t).rank ≤ (diagonal a).rank := by
    intro t s
    have e : diagonal a + s • B' t = Pᵀ * (A + s • B t) * P := by
      rw [← haSpec]
      simp only [B', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, ← haSpec, hr, hr]
    exact hASpec _ (add_mem hAMem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)))
  have hBlockZero : ∀ t i i', a i = 0 → a i' = 0 → B' t i i' = 0 := fun t i i' hi hi' =>
    entry_zero_of_rank_max a (B' t) (hrank t) hi hi'
  obtain ⟨N, hN, hNSpec⟩ := exists_nondegenerate_in_commutatorSpan B' a hB' hKerTrivial hdiag hBlockZero
  refine ⟨Qᵀ * N * Q, congr_mem_commutatorSpan B hPQ hN, ?_⟩
  have hQDetNe : Q.det ≠ 0 := by
    intro h
    have := congrArg det hPQ
    rw [det_mul, det_one, h, mul_zero] at this
    exact zero_ne_one this
  rw [det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero hQDetNe hNSpec) hQDetNe

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
