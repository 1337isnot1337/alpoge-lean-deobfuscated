/- Reading edition
Shows insertion keeps degrees of old components, increases the component count by the
number of inserted nodes, and gives new components degree zero with the expected incident
nodes
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem insertion_degree_bookkeeping : InsertionDegreeStep := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R
  refine ⟨fun i => by rw [(h L S').1, (h L S).1, e.genus2, R.val], ?_, fun β hβ => ⟨?_, ?_⟩⟩
  · have h1 : (Finset.univ : Finset S'.ι) = Finset.univ.map e.ι ∪ E.image new := by
      ext i'
      simpa using R.all i'
    have h2 : Disjoint (Finset.univ.map e.ι) (E.image new) := by
      rw [Finset.disjoint_left]
      intro i' h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨β, hβ, h3⟩ := Finset.mem_image.mp h2
      exact (R.newBranchProps β hβ).1 i h3.symm
    change Finset.univ.card = Finset.univ.card + _
    rw [h1, Finset.card_union_of_disjoint h2, Finset.card_map, Finset.card_image_of_injOn R.inj]
  · rw [(h L S').1, (R.newBranchProps β hβ).2.1, (R.newBranchProps β hβ).2.2]
    rfl
  · have n1 := (hE β hβ).1
    have ne : S'.other4 (e.up β) ≠ S'.other4 (e.up (S.other4 β)) := fun h =>
      S.mem_int_image_iff.mp n1 (e.up.injective (S'.swap_injective2 h)).symm
    have h1 : ({S'.other4 (e.up β), S'.other4 (e.up (S.other4 β))} : Finset S'.ComponentPlace) = S'.nodeSupport2.filter fun γ => γ.1 = new β := by
      refine Finset.eq_of_subset_of_card_le (fun γ hγ => ?_) ?_
      · rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Finset.mem_filter.mpr ⟨S'.swap_mem_branches_iff.mpr ((R.nodes β).mpr n1), (R.cut β hβ).1⟩
        · rw [Finset.mem_singleton.mp hγ]
          exact Finset.mem_filter.mpr
            ⟨S'.swap_mem_branches_iff.mpr ((R.nodes _).mpr (S.swap_mem_branches_iff.mpr n1)), (R.cut β hβ).2⟩
      · rw [Finset.card_pair ne]
        exact (R.newBranchProps β hβ).2.2.le
    intro γ hγ
    have := Finset.ext_iff.mp h1 γ
    simpa [hγ] using this.symm

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
