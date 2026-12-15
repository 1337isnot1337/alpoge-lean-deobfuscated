/- Reading edition
Proves that for a transitive configuration with nonnegative degrees and positive total
degree, a nonempty one sided set of degree zero nodes has fewer elements than the
components it touches
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem count_of_combinatorial_bound : CountingPrinciple := by
  intro h L _ S E conn hS hd hE ⟨β₀, h0⟩ hq
  let T := Finset.univ.filter fun i => ∃ β : S.ComponentPlace, β.1 = i ∧ (β ∈ E ∨ S.other4 β ∈ E)
  have hT : {i | ∃ β : S.ComponentPlace, β.1 = i ∧ (β ∈ E ∨ S.other4 β ∈ E)} = (T : Set S.ι) := by simp [T]
  have d0 : ∀ i ∈ T, S.d i = 0 := fun i hi => by
    obtain ⟨β, rfl, hβ | hβ⟩ := (Finset.mem_filter.mp hi).2
    · exact (hq β hβ).1
    · exact S.mapEq β ▸ (hq _ hβ).2
  have c1 : (E ∪ E.image S.other4).card = 2 * E.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ S.swap_injective2, two_mul]
    refine Finset.disjoint_right.mpr fun γ h1 h2 => ?_
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp h1
    exact (hE β hβ).2 h2
  have mem : ∀ β, β ∈ E ∪ E.image S.other4 ↔ β ∈ E ∨ S.other4 β ∈ E := fun β => by
    rw [Finset.mem_union, Finset.mem_image]
    exact or_congr_right ⟨fun ⟨γ, h1, h2⟩ => by rwa [← h2, S.mapEq], fun h => ⟨_, h, S.mapEq β⟩⟩
  have c2 : (S.nodeSupport2.filter fun β => β.1 ∈ T).card = 2 * T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := S.nodeSupport2.filter fun β => β.1 ∈ T) (f := fun β : S.ComponentPlace => β.1) (t := T)
      fun β hβ => (Finset.mem_filter.mp (Finset.mem_coe.mp hβ)).2, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := (h L S).1 i
    rw [d0 i hi, (hS i).2 (d0 i hi)] at h1
    rw [← (by omega : S.val i = 2), NodalConfiguration.val, Finset.filter_filter]
    congr 1
    exact Finset.filter_congr fun β _ => ⟨And.right, fun h => ⟨h ▸ hi, h⟩⟩
  have sub : E ∪ E.image S.other4 ⊆ S.nodeSupport2.filter fun β => β.1 ∈ T := fun β hβ => by
    have h1 := (mem β).mp hβ
    exact Finset.mem_filter.mpr ⟨h1.elim (fun h => (hE _ h).1) fun h => S.swap_mem_branches_iff.mp (hE _ h).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, β, rfl, h1⟩⟩
  rw [hT, Set.ncard_coe_finset]
  by_contra hle
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have all := conn T ⟨β₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β₀, rfl, .inl h0⟩⟩ fun β hβ => by
    by_cases hn : β ∈ S.nodeSupport2
    · have h1 := (mem β).mp (eq ▸ Finset.mem_filter.mpr ⟨hn, hβ⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl, by rw [S.mapEq]; exact h1.symm⟩
    · rwa [S.not_mem_branches_iff.mp hn]
  exact hd.ne' (Finset.sum_eq_zero fun i _ => d0 i (Set.eq_univ_iff_forall.mp all i))

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
