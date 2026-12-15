/- Reading edition
Bounds a sum over branch pairs filtered by a degree predicate on both endpoints,
assembling a covering hypothesis and summation estimates into the stated counting
conclusion for reduction models.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem filtered_pair_sum_bound : SymmetricInsertionStep := by
  intro hGen hH hRel L Ω F _ _ _ _ _ _ t hB X b S M hM q
  let s := S.nodeSupport2.filter fun β => q (S.d β.1) ∧ q (S.d (S.other4 β).1)
  have hSwapClosed : ∀ β ∈ s, S.other4 β ∈ s := fun β hβ => Finset.mem_filter.mpr
    ⟨S.swap_mem_branches_iff.mpr (Finset.mem_filter.mp hβ).1, by rw [S.mapEq]; exact (Finset.mem_filter.mp hβ).2.symm⟩
  obtain ⟨E, hs, e1, -⟩ := exists_involution_transversal S.other4 s hSwapClosed (fun β _ => S.mapEq β)
    (fun β h => S.mem_int_image_iff.mp (Finset.mem_filter.mp h).1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.IsOneSidedNodeSet E := fun β hβ => ⟨(Finset.mem_filter.mp (hs hβ)).1, (e1 β (hs hβ)).mp hβ⟩
  have hq : ∀ β ∈ S.nodeSupport2, β ∈ E ∨ S.other4 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.other4 β).1) := fun β hβ =>
    ⟨fun h => (Finset.mem_filter.mp (h.elim (fun h => hs h) fun h => S.mapEq β ▸ hSwapClosed _ (hs h))).2,
      fun h => or_iff_not_imp_right.mpr (e1 β (Finset.mem_filter.mpr ⟨hβ, h⟩)).mpr⟩
  have H := hH L Ω F t hB X b S M hM
  choose! c c0 c1 using fun β hβ => (H β hβ).1
  obtain ⟨S', M', e, new, h', R, hm⟩ := hGen L Ω F t hB X b S M hM E c hE fun β hβ =>
    (H β (hE β hβ).1).2.1 _ (c0 β (hE β hβ).1) (c1 β (hE β hβ).1)
  have hNewRel : ∀ β ∈ E, M.IsMidpointValuation b.1 β (M'.v (new β)) := fun β hβ =>
    ⟨c β, c0 β (hE β hβ).1, c1 β (hE β hβ).1, hm β hβ⟩
  refine ⟨E, S', M', e, new, hE, hq, h', R, fun j hj h i' => ?_⟩
  obtain ⟨π, ρ, h1, h2⟩ := hRel L Ω F t hB X b S M hM j hj h
  rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
  · exact ⟨e.ι (π i), fun f => by rw [e.v, e.v, (h1 i).2]⟩
  have n1 := (hE β hβ).1
  have hRhoMem : ρ β ∈ S.nodeSupport2 := S.mem_int_image_iff.mpr fun h => S.mem_int_image_iff.mp n1 (ρ.injective ((h2 β).2.1.trans h))
  rcases (hq _ hRhoMem).mpr (by
    rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1]
    exact (hq β n1).mp (.inl hβ)) with h3 | h3
  · exact ⟨_, (h2 β).2.2 n1 _ _ (hNewRel β hβ) (hNewRel _ h3)⟩
  · exact ⟨_, (h2 β).2.2 n1 _ _ (hNewRel β hβ) (S.mapEq (ρ β) ▸ (H _ (hE _ h3).1).2.2.2 _ (hNewRel _ h3))⟩

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
