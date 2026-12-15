/- Reading edition
Shows that for any finite family of finite index sets and a forbidden finite set, there
exist involutive renaming swaps moving each set to pairwise disjoint fresh targets
avoiding the forbidden set.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_disjoint_involutive_swaps {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset CoordSlot) (V : Finset CoordSlot) :
    ∃ (g : σ → RenamingGroup) (J : σ → Finset CoordSlot), (∀ i ∈ s, isInvolutiveSwap (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, J, hJ2, hBound⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := exists_involutive_swap_disjoint (E a) (V ∪ s.biUnion J)
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hex, Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp hJ').1,
          (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).1⟩⟩
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hia]
        exact hJ2 i hi
    · have key : ∀ j ∈ s, Disjoint J' (J j) := fun j hj =>
        ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).2).mono_right
          (Finset.subset_biUnion_of_mem J hj)
      intro i hi j hj hij
      by_cases hia : i = a <;> by_cases hja : j = a
      · exact absurd (hia.trans hja.symm) hij
      · subst hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hja
        simp only [Function.update_self, Function.update_of_ne hja]
        exact key j hj'
      · subst hja
        have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        simp only [Function.update_self, Function.update_of_ne hia]
        exact (key i hi').symm
      · have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hja
        simp only [Function.update_of_ne hia, Function.update_of_ne hja]
        exact hBound i hi' j hj' hij

end ZeroEstimates
