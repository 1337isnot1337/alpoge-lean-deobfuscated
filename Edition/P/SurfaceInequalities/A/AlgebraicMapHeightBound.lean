/- Reading edition
Shows adjoining 1 does not change the generated ℚ-subfield, then bounds the height of any
finite family by a multiple of the height of algebraic generators.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter IntermediateField
open scoped Pointwise Classical

namespace AlgebraicHeightBoundProof

theorem adjoin_insert_one {K : Type} [Field K] [CharZero K] (s : Set K) :
    adjoin ℚ (insert 1 s) = adjoin ℚ s := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (rfl | hx)
    · exact one_mem _
    · exact subset_adjoin _ _ hx
  · exact adjoin.mono _ _ _ (Set.subset_insert _ _)

end AlgebraicHeightBoundProof

theorem sigma_relation_definability_holds : AlgebraicMapImplication := by
  intro _ halg hRank I U K _ _ _ φ κ _ a hφ ha ι _ c
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  obtain ⟨h1, h2, h3⟩ := hRank I U K φ κ a hφ ha
  set H : Finset K := insert 1 (Finset.univ.image a) with hH
  set S : Finset K := insert 1 (Finset.univ.image c) with hS
  have hOneMemH : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hS1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hE : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    rw [← AlgebraicHeightBoundProof.adjoin_insert_one (Set.range a)]
    congr 1
    simp [H]
  have hAlgAdjoin : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := hE ▸ ha
  obtain ⟨f, n, hf, hdom⟩ := halg K H S hOneMemH hAlgAdjoin
  have hNonzeroH : ∃ s ∈ H, s ≠ 0 := ⟨1, hOneMemH, one_ne_zero⟩
  have hSNonzero : ∃ s ∈ S, s ≠ 0 := ⟨1, hS1, one_ne_zero⟩
  have hNonzeroPow : ∀ k : ℕ, ∃ s ∈ H ^ k, s ≠ 0 := fun k => ⟨1 ^ k, Finset.pow_mem_pow hOneMemH, by simp⟩
  have hfSNonzero : ∃ s ∈ {f} * S, s ≠ 0 :=
    ⟨f * 1, Finset.mul_mem_mul (Finset.mem_singleton_self f) hS1, by simpa using hf⟩
  have hPowEventually : ∀ k : ℕ, ∀ᶠ i in U, finsetHeight (φ i) (H ^ k) = k * finsetHeight (φ i) H := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h2]; simp
    | succ k ih =>
      filter_upwards [(h1 (H ^ k) H (hNonzeroPow k) hNonzeroH).1, ih] with i hi hik
      rw [pow_succ, hi.2, hik]
      push_cast
      ring
  obtain ⟨C, hC⟩ := (h1 ({f} * S) (H ^ n) hfSNonzero (hNonzeroPow n)).2 hdom
  refine ⟨n + |C|, ?_⟩
  filter_upwards [hC, hPowEventually n, (h1 {f} S ⟨f, Finset.mem_singleton_self f, hf⟩ hSNonzero).1,
    (h1 H H hNonzeroH hNonzeroH).1, h3 κ a, h3 ι c] with i hEq93 hni hPair14 hSpec88 hVal12 hSt
  rw [hPair14.2, h2, zero_add, hni, hSt, hVal12] at hEq93
  rw [hVal12] at hSpec88
  have h0 := hSpec88.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (abs_nonneg C) h0, mul_nonneg hn h0]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
