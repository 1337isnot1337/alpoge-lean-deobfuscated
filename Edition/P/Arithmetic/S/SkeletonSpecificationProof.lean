/- Reading edition
Describes the low-gap partner of a special node whose involution image has value two,
including which nodes share its component. Then proves the skeleton specification step
from the glued skeleton data.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem low_gap_partner_properties {L : Type} [Field L] (S : NodalConfiguration L) {β : S.ComponentPlace} (hβ : β ∈ S.nodeSupport2) (h : S.val (S.other4 β).1 = 2) :
    S.proximity2 β ∈ S.nodeSupport2 ∧ S.proximity2 β ≠ β ∧ ∀ γ ∈ S.nodeSupport2, γ.1 = (S.other4 β).1 ↔ γ = S.other4 β ∨ γ = S.other4 (S.proximity2 β) := by
  have ex : ∃ β' ∈ S.nodeSupport2, β' ≠ β ∧ (S.other4 β').1 = (S.other4 β).1 := by
    obtain ⟨γ, h1, h2⟩ := Finset.exists_mem_ne (show 1 < S.val (S.other4 β).1 by omega) (S.other4 β)
    exact ⟨S.other4 γ, S.swap_mem_branches_iff.mpr (Finset.mem_filter.mp h1).1, fun e => h2 (by rw [← e, S.mapEq]),
      by rw [S.mapEq]; exact (Finset.mem_filter.mp h1).2⟩
  obtain ⟨f1, f2, hIff10⟩ := ex.choose_spec
  rw [show ex.choose = S.proximity2 β from (dif_pos ex).symm] at f1 f2 hIff10
  have e : ({S.other4 β, S.other4 (S.proximity2 β)} : Finset S.ComponentPlace) = S.nodeSupport2.filter fun γ => γ.1 = (S.other4 β).1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)) ?_
    · exact Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr hβ, rfl⟩
    · exact Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr f1, hIff10⟩
    · rw [Finset.card_pair fun e => f2 (S.swap_injective2 e).symm]
      exact h.le
  exact ⟨f1, f2, fun γ hγ => by simpa [hγ] using (Finset.ext_iff.mp e γ).symm⟩

theorem skeleton_spec_holds : SkeletonSpecStep := by
  intro hC hA L _ S
  obtain ⟨a1, a2, a3, hA4⟩ := hA L S
  refine ⟨a1, a2, a3, fun β hβ h => ?_, fun hS β hβ => ?_, hA4, fun S' I => ?_⟩
  · obtain ⟨f1, f2, hIff10⟩ := low_gap_partner_properties S hβ h
    have tt := (hIff10 _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)
    exact ⟨f1, f2, (S.swap_injective2 ((((low_gap_partner_properties S f1 (tt ▸ h)).2.2 _ (S.swap_mem_branches_iff.mpr hβ)).mp
      tt.symm).resolve_left fun e => f2 (S.swap_injective2 e).symm)).symm, hIff10⟩
  · have hSwap := S.swap_mem_branches_iff.mpr hβ
    have h1 := hS.2 β hβ
    have h2 := (hS.1 β.1).1
    simp only [NodalConfiguration.positiveDegreeBranches, Finset.mem_filter, hβ, hSwap, true_and]
    refine ⟨by omega, fun h => ?_⟩
    have d0 : S.d (S.other4 β).1 = 0 := by
      have := (hS.1 (S.other4 β).1).1
      omega
    have v2 : S.val (S.other4 β).1 = 2 := by
      have := a1 (S.other4 β).1
      rw [d0, (hS.1 _).2 d0] at this
      omega
    obtain ⟨f1, -, hIff10⟩ := low_gap_partner_properties S hβ v2
    have hSwapF := S.swap_mem_branches_iff.mpr f1
    exact ⟨v2, f1, S.mapEq (S.proximity2 β) ▸ (hS.2 _ hSwapF).mp ((hIff10 _ hSwapF).mpr (.inr rfl) ▸ d0)⟩
  have bij : Function.Bijective I.mapBranch :=
    have tb := fun i => Place5.transport_bijective ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩
    ⟨I.π.injective.sigma_map (β₂ := fun i => Place5 L (S'.K i)) fun i => (tb i).1,
      I.π.surjective.sigma_map (β₂ := fun i => Place5 L (S'.K i)) fun i => (tb i).2⟩
  refine ⟨bij, fun h => ?_⟩
  have nd : ∀ β, I.mapBranch β ∈ S'.nodeSupport2 ↔ β ∈ S.nodeSupport2 := fun β => by
    rw [S.mem_int_image_iff, S'.mem_int_image_iff, ← h, bij.1.ne_iff]
  refine ⟨nd, fun i => ?_⟩
  have g := (hC.inertiaAux _ _ _ ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩).2
  have v : S'.val (I.π i) = S.val i := (Finset.card_bijective _ bij fun β => by
    rw [Finset.mem_filter, Finset.mem_filter, nd]
    exact and_congr_right' I.π.injective.eq_iff.symm).symm
  exact ⟨by rw [(hA L S').1, a1, g, v], v, g⟩

end ArithmeticCore.ValuedFunctionFields.LocalData
