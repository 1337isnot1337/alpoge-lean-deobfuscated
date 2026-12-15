/- Reading edition
Transfers a property between two local data sets along an embedding, matching membership
in the three-branch matrix sets through the embedding and using an iterated quantitative
bound.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem transfer_along_embedding : RefinementTransferStep := by
  intro sk L Ω F _ _ _ _ S S' M M' e T two hInput out
  have nd : ∀ β, β ∈ S'.nodeSupport2 ↔ e.up β ∈ S.nodeSupport2 := fun β => by
    rw [S'.mem_int_image_iff, ← e.up.injective.ne_iff, hInput, NodalConfiguration.next]
    split_ifs with h
    · have : e.up β ∈ S.nodeSupport2 := S.mem_int_image_iff.mpr fun h' => out β.1 (by rwa [h', e.fst] at h)
      exact iff_of_true ((sk L S).2.2.2.1 _ this (two _ h)).2.1 this
    · exact S.mem_int_image_iff.symm
  refine ⟨nd, fun i => ?_⟩
  rw [(sk L S).1, (sk L S').1, e.genus2]
  congr 2
  refine Finset.card_bij (fun β _ => e.up β) (fun β h => ?_) (fun _ _ _ _ h => e.up.injective h) fun γ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(nd β).mp h1, by rw [e.fst, h2]⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨β, rfl⟩ := e.map_inl3 γ i h2
    exact ⟨β, Finset.mem_filter.mpr ⟨(nd β).mpr h1, e.ι.injective (by rw [← e.fst, h2])⟩, rfl⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
