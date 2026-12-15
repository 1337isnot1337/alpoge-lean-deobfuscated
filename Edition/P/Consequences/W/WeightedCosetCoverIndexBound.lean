/- Reading edition
Bounds a subgroup index by one plus the number of covering sets contained in single cosets
plus twice the number contained in opposite coset pairs.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

private noncomputable def chosenCoset {G : Type} [AddCommGroup G] (H : AddSubgroup G) (A : Set G) :
    G ⧸ H := by
  classical
  exact if h : A.Nonempty then (h.some : G ⧸ H) else 0

private theorem exists_mem_chosen_coset {G : Type} [AddCommGroup G] (H : AddSubgroup G)
    {A : Set G} (hA : A.Nonempty) : ∃ a ∈ A, (a : G ⧸ H) = chosenCoset H A := by
  refine ⟨hA.some, hA.some_mem, ?_⟩
  simp only [chosenCoset, hA, ↓reduceDIte]

theorem weighted_coset_index_bound : WeightedCosetIndexBound := by
  intro G _ H S T hS hT hcover
  classical
  let F : Finset (G ⧸ H) := insert 0 ((S.map (chosenCoset H)).toFinset ∪
    (T.map (chosenCoset H)).toFinset ∪ (T.map fun B => -chosenCoset H B).toFinset)
  have hF : ∀ q : G ⧸ H, q ∈ F := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [F, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map]
    rcases hcover g with hg | ⟨A, hA, hgA⟩ | ⟨B, hB, hgB⟩
    · exact Or.inl ((QuotientAddGroup.eq_zero_iff g).2 hg)
    · obtain ⟨a, ha, hq⟩ := exists_mem_chosen_coset H ⟨g, hgA⟩
      refine Or.inr (Or.inl (Or.inl ⟨A, hA, ?_⟩))
      rw [← hq, QuotientAddGroup.eq_iff_sub_mem]
      exact hS A hA a ha g hgA
    · obtain ⟨b, hb, hq⟩ := exists_mem_chosen_coset H ⟨g, hgB⟩
      rcases hT B hB b hb g hgB with h | h
      · refine Or.inr (Or.inl (Or.inr ⟨B, hB, ?_⟩))
        rw [← hq, QuotientAddGroup.eq_iff_sub_mem]
        exact h
      · refine Or.inr (Or.inr ⟨B, hB, ?_⟩)
        rw [← hq, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq_iff_sub_mem]
        convert H.neg_mem h using 1
        abel
  have hsurj : Function.Surjective ((↑) : F → G ⧸ H) := fun q => ⟨⟨q, hF q⟩, rfl⟩
  have : Finite (G ⧸ H) := Finite.of_surjective _ hsurj
  refine ⟨Nat.card_pos, ?_⟩
  calc H.index ≤ Nat.card F := Nat.card_le_card_of_surjective _ hsurj
    _ = F.card := Nat.card_eq_finsetCard F
    _ ≤ 1 + S.length + 2 * T.length := by
      refine (Finset.card_insert_le _ _).trans ?_
      grw [Finset.card_union_le, Finset.card_union_le, List.toFinset_card_le, List.toFinset_card_le,
        List.toFinset_card_le]
      simp only [List.length_map]
      omega

end ArithmeticResults
