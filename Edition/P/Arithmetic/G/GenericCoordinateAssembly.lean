/- Reading edition
Combines a standard filtration, coordinate and coefficient bounds with a Gauss hypothesis
to derive a further reduction statement for a function.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem generic_coordinate_assembly : NodalReductionConsequencesStep := by
  intro hC hK hBound hG L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have k := hK L Ω F b S V hb hV
  have ch := hBound L Ω F b S V hb hV f hn.full
  let e := Fintype.equivFin S.ι
  let B := S.nodeSupport2.filter fun β => e β.1 < e (S.other4 β).1
  have hMemB : ∀ β, β ∈ B ↔ β ∈ S.nodeSupport2 ∧ e β.1 < e (S.other4 β).1 := fun β => Finset.mem_filter
  have hNotMemSwap : ∀ β ∈ S.nodeSupport2, β ∉ B ↔ S.other4 β ∈ B := fun β hβ => by
    have := e.injective.ne (S.other β (S.mem_int_image_iff.1 hβ))
    rw [hMemB, hMemB, S.swap_mem_branches_iff, S.mapEq]
    simp only [hβ, true_and]
    omega
  have card : S.nodeSupport2.card = 2 * B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.nodeSupport2) fun β => e β.1 < e (S.other4 β).1
    have h2 : (S.nodeSupport2.filter fun β => ¬e β.1 < e (S.other4 β).1) = B.image S.other4 := by
      ext β
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun h => ⟨S.other4 β, (hNotMemSwap β h.1).1 fun hh => h.2 ((hMemB β).1 hh).2, S.mapEq β⟩, ?_⟩
      rintro ⟨γ, hγ, rfl⟩
      have h3 := (hMemB γ).1 hγ
      exact ⟨S.swap_mem_branches_iff.2 h3.1, by rw [S.mapEq]; exact h3.2.not_gt⟩
    rw [h2, Finset.card_image_of_injective _ S.swap_injective2] at h1
    exact h1.symm.trans (two_mul _).symm
  obtain ⟨h1, h2⟩ := hG L Ω F b S V hb hV f B S.other4 hn.full fun β hβ =>
    ⟨hn.glue β ((hMemB β).1 hβ).1, fun h => (hNotMemSwap β ((hMemB β).1 hβ).1).2 h hβ⟩
  have h3 := hn.count
  have hSymmetric := fun q hq (h : ∀ β ∈ S.nodeSupport2, β.2.val (q β.1) = (S.other4 β).2.val (q (S.other4 β).1)) =>
    h2 (by omega) q hq fun β hβ => h β ((hMemB β).1 hβ).1
  refine ⟨by omega, hSymmetric, fun β β' hβ => ⟨fun h => by_contra fun hNot => ?_, ?_⟩⟩
  · let χ : S.ComponentPlace → L := fun γ => if γ = β ∨ γ = S.other4 β then 1 else 0
    let T : Finset S.ComponentPlace := insert β (insert β' S.nodeSupport2)
    have hAllT : ∀ γ ∈ T, V.IsRegular3 f γ := fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hβ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact h.2.1
      · exact (hn.glue γ hγ).1
    have : ∀ i, ∃ q : S.K i, (∀ P, V.IsRegular3 f ⟨i, P⟩ → P.OrderAtLeast3 0 q) ∧ ∀ P, ⟨i, P⟩ ∈ T → P.val q = χ ⟨i, P⟩ := fun i => by
      obtain ⟨Q, hQ⟩ := exists_pole_of_nonconstant hC ((k.taylorGaussNorm i f).1 (ch.taylorGaussNorm i)).2
      obtain ⟨q, hqMem, hqSpec⟩ := hC.weightEnergy L (S.K i) (T.preimage (fun P => (⟨i, P⟩ : S.ComponentPlace))
        (sigma_mk_injective (β := fun i => Place5 L (S.K i))).injOn) Q
        (fun P => algebraMap L _ (χ ⟨i, P⟩)) (fun _ => 1) fun hh => hQ (hAllT ⟨i, Q⟩ (Finset.mem_preimage.1 hh))
      simp only [Finset.mem_preimage, order_sub_const_ge_one_iff hC] at hqMem hqSpec
      refine ⟨q, fun P hP => ?_, fun P hP => (hqMem P hP).2⟩
      by_cases hT : ⟨i, P⟩ ∈ T
      · exact (hqMem P hT).1
      · exact hqSpec P hT (by rintro rfl; exact hQ hP)
    choose q hqMem hqSpec using this
    obtain ⟨a, ha, hq⟩ := hSymmetric q (fun γ hγ => hqMem _ _ hγ) fun γ hγ => by
      rw [hqSpec _ _ (by simp [T, hγ]), hqSpec _ _ (by simp [T, S.swap_mem_branches_iff.2 hγ])]
      refine if_congr (or_comm.trans (or_congr ?_ S.swap_injective2.eq_iff.symm)) rfl rfl
      exact ⟨fun h => by rw [show γ = _ from h]; exact S.mapEq β, fun h => by rw [← h]; exact (S.mapEq γ).symm⟩
    have h4 := h.2.2 a ha
    unfold ReductionData5.ev at h4
    rw [hq, hq, hqSpec _ _ (by simp [T]), hqSpec _ _ (by simp [T])] at h4
    simp [χ, hNot] at h4
  · rintro (rfl | rfl)
    · exact branch_rel_refl V hβ
    · by_cases h : β ∈ S.nodeSupport2
      · exact hn.glue β h
      · rw [S.not_mem_branches_iff.1 h]; exact branch_rel_refl V hβ

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
