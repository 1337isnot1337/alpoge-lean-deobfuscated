/- Reading edition
Combines structure data of a nodal configuration with a bound on the bad set cardinality
to derive a packaged counting statement for the iterated group action.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem bad_set_card_statement : IntegralSaturationGoal := by
  intro hS hK hP hAux hB hL hW L _ S G e ζ lam D hDCondition hDAux
  obtain ⟨-, -, -, hVertexInvolution, hVertexMem, -, -⟩ := hS L S
  have hf : ∀ β ∈ S.positiveDegreeBranches, S.proximity2 (S.proximity2 β) = β ∧ S.proximity2 β ∈ S.positiveDegreeBranches := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (hVertexMem D.validity β hn).2 hβ
    ⟨(hVertexInvolution β hn h.1).2.2.1, h.2⟩
  have hOverlapNonneg : ∀ β, 0 ≤ edgeWeight2 S e lam β := fun β => by unfold edgeWeight2; positivity
  have hOverlap2 := fun p => hW L S (edgeWeight2 S e lam) p D.validity fun β hβ =>
    ⟨hOverlapNonneg β, by unfold edgeWeight2; rw [(hf β hβ).1, add_comm]⟩
  have hANonneg : 0 ≤ G.A e ζ := by
    unfold GraphAutomorphism.A eigenAge
    positivity
  by_cases hA : 2 ≤ G.A e ζ
  · exact ⟨hOverlap2 _ (.inl (by linarith)), .inl hA⟩
  obtain ⟨-, -, hIndexBound, hDiagEntry2⟩ := hP L S G e ζ lam D
  have small : ∀ i, G.Invariant2 i ∨ S.d i < 5000 := fun i => by
    by_contra h
    push Not at h
    exact hA (hIndexBound i h.1 h.2)
  have sh := hAux L S G e ζ lam D
  obtain ⟨l1, hLengthSpec, hLengthAux, hLengthBound⟩ := hL L S D.validity D.conn
  by_cases hExistsUnfixed : ∃ i, ¬G.Invariant2 i ∧ 0 < S.d i
  · by_cases hsome : ∃ i, G.Invariant2 i ∧ 0 < S.d i
    · obtain ⟨β, hβ, h1, h2⟩ := l1 {i | G.Invariant2 i} hsome hExistsUnfixed
      have hFirstCoordNe : (S.proximity2 β).1 ≠ β.1 := fun h => h1 (h ▸ h2)
      refine ⟨?_, .inr ⟨β, hβ, (sh β hβ).2.2 (fun h => (mem_filter.1 h).2.1 ((sh β hβ).2.1 h2)) (small _) (small _)⟩⟩
      rcases hB L S G e ζ lam D β hβ h1 h2 with h | ⟨g1, d1, h⟩ | ⟨h, β', hβ', e1, e2, h'⟩
      · exact hOverlap2 _ (.inr (.inr (.inl ⟨β, hβ, .inl hFirstCoordNe, by linarith⟩)))
      · exact .inr ⟨β, hβ, g1, d1, by linarith⟩
      · exact hOverlap2 _ (.inr (.inr (.inr ⟨β, hβ, β', hβ', hFirstCoordNe, e1, e2, by linarith⟩)))
    · have hd : ∀ i, S.d i < 5000 := fun i => (small i).elim
        (fun h => lt_of_le_of_lt (not_lt.1 fun h' => hsome ⟨i, h, h'⟩) (by norm_num)) id
      have hc := hDCondition.trans (hLengthBound 5000 hd (le_trans (by norm_num) hDCondition))
      have hc' : (10 : ℝ) ^ 20 ≤ 5000 * S.positiveDegreeBranches.card := by exact_mod_cast hc
      have hsub : G.movedEdges ⊆ S.positiveDegreeBranches := filter_subset _ _
      have hcard : ((S.positiveDegreeBranches \ G.movedEdges).card : ℝ) + G.movedEdges.card = S.positiveDegreeBranches.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have hOverlapLower : ∀ β ∈ S.positiveDegreeBranches \ G.movedEdges, 1 / 10 ^ 11 ≤ edgeWeight2 S e lam β := fun β hβ =>
        (sh β (mem_sdiff.1 hβ).1).2.2 (mem_sdiff.1 hβ).2 (small _) (small _)
      have hsum := (card_nsmul_le_sum _ _ _ hOverlapLower).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun β _ _ => hOverlapNonneg β)
      rw [nsmul_eq_mul] at hsum
      push Not at hA
      obtain ⟨β, hβ⟩ : (S.positiveDegreeBranches \ G.movedEdges).Nonempty := by
        rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
        linarith
      exact ⟨hOverlap2 _ (.inr (.inl (by linarith))), .inr ⟨β, (mem_sdiff.1 hβ).1, hOverlapLower β hβ⟩⟩
  · have hfix : ∀ i, 0 < S.d i → G.Invariant2 i := fun i hi => by_contra fun h => hExistsUnfixed ⟨i, h, hi⟩
    have hn : S.nodeSupport2 ≠ ∅ := fun h => hDAux.elim (fun h' => h' h) fun h' =>
      h' ((hK L S G e ζ lam D).2.2.2.2.2.2.2 fun i => hfix i (hLengthSpec h i))
    obtain ⟨β, hβ, h⟩ := hLengthAux hn
    have h1 := (sh β hβ).1 (hfix _ (mem_filter.1 hβ).2) (hfix _ (mem_filter.1 (hf β hβ).2).2)
    exact ⟨hOverlap2 _ (.inr (.inr (.inl ⟨β, hβ, h.imp_right fun h => by omega, by linarith⟩))),
      .inr ⟨β, hβ, le_trans (by norm_num) h1⟩⟩

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
