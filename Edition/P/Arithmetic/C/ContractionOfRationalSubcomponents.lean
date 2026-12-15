/- Reading edition
Builds the contracted node involution on places outside a contractible component set T by
following partners and sibling branches, proving it is an involution with finite support
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

namespace Contraction

variable {L : Type} [Field L] (S : NodalConfiguration L) (T : Set S.ι)

theorem partner_sibling_fst_eq (β : S.ComponentPlace) : (S.other4 (S.proximity2 β)).1 = (S.other4 β).1 := by
  unfold NodalConfiguration.proximity2
  split_ifs with h
  · exact h.choose_spec.2.2
  · rfl

theorem sibling_eq_self_or_mem_nodes (β : S.ComponentPlace) : S.proximity2 β = β ∨ S.proximity2 β ∈ S.nodeSupport2 := by
  unfold NodalConfiguration.proximity2
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem mem_nodes_of_partner_fst_ne {γ : S.ComponentPlace} (h : (S.other4 γ).1 ≠ γ.1) : γ ∈ S.nodeSupport2 :=
  S.mem_int_image_iff.mpr fun e => h (by rw [e])

variable {S T}

theorem eq_or_eq_sibling_of_partner_fst_eq (hK : SkeletonAxioms) (hT : S.ContractibleComponents T) {η γ : S.ComponentPlace} (hη : η ∈ S.nodeSupport2) (hj : (S.other4 η).1 ∈ T)
    (hγ : γ ∈ S.nodeSupport2) (he : (S.other4 γ).1 = (S.other4 η).1) : γ = η ∨ γ = S.proximity2 η := by
  rcases (hT.small _ hj).2 with h1 | h2
  · left
    have hValLe : S.val (S.other4 η).1 ≤ 1 := by omega
    unfold NodalConfiguration.val at hValLe
    exact S.swap_injective2 (Finset.card_le_one.mp hValLe _ (Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr hγ, he⟩) _
      (Finset.mem_filter.mpr ⟨S.swap_mem_branches_iff.mpr hη, rfl⟩))
  · obtain ⟨-, -, -, hiff⟩ := (hK L S).2.2.2.1 η hη h2
    rcases (hiff (S.other4 γ) (S.swap_mem_branches_iff.mpr hγ)).mp he with h | h
    · exact Or.inl (S.swap_injective2 h)
    · exact Or.inr (S.swap_injective2 h)

theorem exists_branch_of_mem_contraction (hT : S.ContractibleComponents T) {i : S.ι} (hi : i ∈ T) : ∃ γ ∈ S.nodeSupport2, γ.1 = i := by
  have h : 0 < S.val i := by
    have := (hT.small i hi).2
    omega
  unfold NodalConfiguration.val at h
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp h
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

theorem sibling_fst_not_mem (hT : S.ContractibleComponents T) {η : S.ComponentPlace} (hη : η.1 ∉ T) (hj : (S.other4 η).1 ∈ T) :
    (S.proximity2 η).1 ∉ T := by
  rcases sibling_eq_self_or_mem_nodes S η with h | h
  · rw [h]; exact hη
  · intro hf
    have := hT.hInjective41 (S.other4 (S.proximity2 η)) (S.swap_mem_branches_iff.mpr h) (by rw [partner_sibling_fst_eq]; exact hj)
    rw [S.mapEq] at this
    exact this hf

theorem next_fst_not_mem (hT : S.ContractibleComponents T) {η : S.ComponentPlace} (hη : η.1 ∉ T) : (S.next T η).1 ∉ T := by
  unfold NodalConfiguration.next
  split_ifs with hj
  · exact sibling_fst_not_mem hT hη hj
  · exact hj

theorem mem_nodes_of_partner_mem {η : S.ComponentPlace} (hη : η.1 ∉ T) (hj : (S.other4 η).1 ∈ T) : η ∈ S.nodeSupport2 :=
  mem_nodes_of_partner_fst_ne S fun e => hη (by rw [← e]; exact hj)

theorem next_of_partner_mem {η : S.ComponentPlace} (hj : (S.other4 η).1 ∈ T) : S.next T η = S.proximity2 η := by
  unfold NodalConfiguration.next; rw [if_pos hj]

theorem next_of_partner_not_mem {η : S.ComponentPlace} (hj : (S.other4 η).1 ∉ T) : S.next T η = S.other4 η := by
  unfold NodalConfiguration.next; rw [if_neg hj]

theorem next_next_eq_self (hK : SkeletonAxioms) (hT : S.ContractibleComponents T) {η : S.ComponentPlace} (hη : η.1 ∉ T) :
    S.next T (S.next T η) = η := by
  by_cases hj : (S.other4 η).1 ∈ T
  · have h2 : (S.other4 (S.proximity2 η)).1 ∈ T := by rw [partner_sibling_fst_eq]; exact hj
    rw [next_of_partner_mem hj, next_of_partner_mem h2]
    rcases sibling_eq_self_or_mem_nodes S η with h | h
    · rw [h, h]
    · rcases eq_or_eq_sibling_of_partner_fst_eq hK hT h h2 (mem_nodes_of_partner_mem             hη hj) (partner_sibling_fst_eq S η).symm with h' | h'
      · rw [← h', ← h']
      · exact h'.symm
  · rw [next_of_partner_not_mem hj, next_of_partner_not_mem (by rw [S.mapEq]; exact hη), S.mapEq]

def compat6 {γ : S.ComponentPlace} (h : γ.1 ∉ T) : Σ i : {i // i ∉ T}, Place5 L (S.K i.1) := ⟨⟨γ.1, h⟩, γ.2⟩

theorem outside_inclusion_injective : Function.Injective (S.includeComplementPlace T) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨j, hj⟩, Q⟩ h
  simp only [NodalConfiguration.includeComplementPlace, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

def contractedPartner (hT : S.ContractibleComponents T) (β : Σ i : {i // i ∉ T}, Place5 L (S.K i.1)) : Σ i : {i // i ∉ T}, Place5 L (S.K i.1) :=
  compat6 (next_fst_not_mem hT (η := S.includeComplementPlace T β) β.1.2)

def exists_conjugating (hK : SkeletonAxioms) (hT : S.ContractibleComponents T) : S.ComplementPlaceInvolution T where
  other4 := contractedPartner hT
  pos := by
    obtain ⟨i⟩ := S.pos
    by_cases hi : i ∈ T
    · obtain ⟨γ, hγ, rfl⟩ := exists_branch_of_mem_contraction hT hi
      exact ⟨⟨_, hT.hInjective41 γ hγ hi⟩⟩
    · exact ⟨⟨i, hi⟩⟩
  mapEq β := by
    apply outside_inclusion_injective
    exact next_next_eq_self hK hT (η := S.includeComplementPlace T β) β.1.2
  fin := by
    refine (Set.Finite.preimage (f := S.includeComplementPlace T) (Set.injOn_of_injective outside_inclusion_injective)
      S.nodeSupport2.finite_toSet).subset fun β hβ => ?_
    by_contra hn
    apply hβ
    have h0 : S.other4 (S.includeComplementPlace T β) = S.includeComplementPlace T β := S.not_mem_branches_iff.mp hn
    apply outside_inclusion_injective
    show S.next T (S.includeComplementPlace T β) = S.includeComplementPlace T β
    rw [next_of_partner_not_mem (by rw [h0]; exact β.1.2), h0]
  other β h hc := by
    have hNextEq : (S.next T (S.includeComplementPlace T β)).1 = (S.includeComplementPlace T β).1 := congrArg Subtype.val hc
    have hNextNe : S.next T (S.includeComplementPlace T β) ≠ S.includeComplementPlace T β := fun e => h (outside_inclusion_injective e)
    by_cases hj : (S.other4 (S.includeComplementPlace T β)).1 ∈ T
    · rw [next_of_partner_mem hj] at hNextEq hNextNe
      exact hT.positiveDegreeBranches _ (mem_nodes_of_partner_mem (η := S.includeComplementPlace T β) β.1.2 hj) hj hNextNe hNextEq
    · rw [next_of_partner_not_mem hj] at hNextEq hNextNe
      exact S.other _ hNextNe hNextEq
  spec _ := rfl

theorem lies_on_iff_sp_or_partner {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (M : GaussianRayAgreement Ω F S) (i : S.ι) (x : Place5 Ω F) :
    M.SpecializesToComponent i x ↔ (M.sp x).1 = i ∨ (S.other4 (M.sp x)).1 = i := by
  constructor
  · rintro ⟨γ, rfl, h | h⟩
    · exact Or.inl (by rw [h])
    · right; rw [h, S.mapEq]
  · rintro (h | h)
    · exact ⟨M.sp x, h, Or.inl rfl⟩
    · exact ⟨S.other4 (M.sp x), h, Or.inr (S.mapEq _).symm⟩

theorem exists_specialization_outside_contraction (hK : SkeletonAxioms) (hT : S.ContractibleComponents T) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (M : GaussianRayAgreement Ω F S) (x : Place5 Ω F) : ∃ s : S.ComponentPlace, s.1 ∉ T ∧ ∀ η : S.ComponentPlace, η.1 ∉ T →
      ((s = η ∨ s = S.next T η) ↔ if (S.other4 η).1 ∈ T then M.SpecializesToComponent (S.other4 η).1 x else M.Over x η) := by
  by_cases h0 : (M.sp x).1 ∈ T
  · obtain ⟨δ, hδ, hDeltaEq⟩ := exists_branch_of_mem_contraction hT h0
    have hDeltaMem : δ.1 ∈ T := by rw [hDeltaEq]; exact h0
    refine ⟨S.other4 δ, hT.hInjective41 δ hδ hDeltaMem, fun η hη => ?_⟩
    by_cases hj : (S.other4 η).1 ∈ T
    · rw [if_pos hj, lies_on_iff_sp_or_partner, next_of_partner_mem hj]
      constructor
      · rintro (h | h)
        · left; rw [← hDeltaEq, ← h, S.mapEq]
        · left; rw [← hDeltaEq, ← partner_sibling_fst_eq S η, ← h, S.mapEq]
      · intro h
        have hd : (S.other4 (S.other4 δ)).1 = (S.other4 η).1 := by
          rw [S.mapEq, hDeltaEq]
          rcases h with h | h
          · exact h
          · by_cases hm : M.sp x ∈ S.nodeSupport2
            · have : (S.other4 (M.sp x)).1 ∈ T := by rw [h]; exact hj
              exact absurd this (hT.hInjective41 _ hm h0)
            · rw [S.not_mem_branches_iff.mp hm] at h; exact h
        exact eq_or_eq_sibling_of_partner_fst_eq hK hT (mem_nodes_of_partner_mem hη hj) hj (S.swap_mem_branches_iff.mpr hδ) hd
    · rw [if_neg hj, next_of_partner_not_mem hj]
      show _ ↔ (M.sp x = η ∨ M.sp x = S.other4 η)
      constructor
      · rintro (h | h)
        · exact absurd (by rw [← h, S.mapEq]; exact hDeltaMem) hj
        · exact absurd (by rw [← S.swap_injective2 h]; exact hDeltaMem) hη
      · rintro (h | h)
        · exact absurd (by rw [← h]; exact h0) hη
        · exact absurd (by rw [← h]; exact h0) hj
  · refine ⟨M.sp x, h0, fun η hη => ?_⟩
    by_cases hj : (S.other4 η).1 ∈ T
    · rw [if_pos hj, lies_on_iff_sp_or_partner, next_of_partner_mem hj]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · right; rw [h, partner_sibling_fst_eq]
      · rintro (h | h)
        · exact absurd (by rw [h]; exact hj) h0
        · exact eq_or_eq_sibling_of_partner_fst_eq hK hT (mem_nodes_of_partner_mem hη hj) hj (mem_nodes_of_partner_mem h0 (by rw [h]; exact hj)) h
    · rw [if_neg hj, next_of_partner_not_mem hj]
      exact Iff.rfl

end Contraction

open Contraction in
theorem contraction_skeleton_exists : ContractionSkeletonStep := by
  intro hK L Ω F _ _ _ _ S T hT
  refine ⟨exists_conjugating hK hT, fun i hi => ?_, fun M => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := exists_branch_of_mem_contraction hT hi
    exact ⟨compat6 (γ := S.other4 γ) (hT.hInjective41 γ hγ hi), by show (S.other4 (S.other4 γ)).1 = γ.1; rw [S.mapEq]⟩
  · have h := fun x => exists_specialization_outside_contraction hK hT M x
    choose s hs hEtaPowBound using h
    refine ⟨fun x => compat6 (hs x), fun p β x => ?_⟩
    show compat6 (hs x) = β ∨ compat6 (hs x) = contractedPartner hT β ↔ _
    rw [← hEtaPowBound x (S.includeComplementPlace T β) β.1.2]
    constructor
    · rintro (h | h)
      · left; exact congrArg (S.includeComplementPlace T) h
      · right; exact congrArg (S.includeComplementPlace T) h
    · rintro (h | h)
      · left; exact outside_inclusion_injective h
      · right; exact outside_inclusion_injective h

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
