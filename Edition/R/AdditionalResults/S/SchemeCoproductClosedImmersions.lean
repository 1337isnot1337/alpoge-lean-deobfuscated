/- Reading edition
Shows that scheme coproduct injections have disjoint images covering the coproduct and
proves that binary and arbitrary coproduct injections are quasi-compact closed immersions.
-/

import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Opens

theorem range_eq_univ_of_contains_summands {ι : Type u} (A : ι → Scheme.{u})
    (W : (∐ A).Opens)
    (hW : ∀ j : ι, Set.range (Sigma.ι A j).base ⊆ Set.range W.ι.base) :
    Set.range W.ι.base = Set.univ := by
  have hsplit :
      (Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)) ≫ W.ι = 𝟙 (∐ A) := by
    refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun j => ?_
    simp [IsOpenImmersion.lift_fac]
  refine Set.eq_univ_of_forall fun x => ?_
  refine ⟨(Sigma.desc fun j => IsOpenImmersion.lift W.ι (Sigma.ι A j) (hW j)).base x, ?_⟩
  simpa using congrArg (fun f : (∐ A) ⟶ (∐ A) => f.base x) hsplit

end AlgebraicGeometry.Scheme.Opens

namespace SchemeGeometry

theorem range_inr_eq_compl_range_inl (X Y : Scheme.{u}) :
    Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base
      = (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)ᶜ := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr ..
  exact h.compl_eq.symm

theorem is_closed_range_inl (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) := by
  have h : IsCompl (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)
      (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := isCompl_range_inl_inr X Y
  have hopen : IsOpen (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) :=
    (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range
  rw [← isOpen_compl_iff, h.compl_eq]
  exact hopen

private theorem is_open_range_inl (X Y : Scheme.{u}) :
    IsOpen (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base) :=
  (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range

theorem is_closed_range_inr (X Y : Scheme.{u}) :
    IsClosed (Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base) := by
  rw [range_inr_eq_compl_range_inl X Y, isClosed_compl_iff]
  exact is_open_range_inl X Y

instance instClosedImmersionInl (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    is_closed_range_inl X Y⟩

instance instClosedImmersionInr (X Y : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  exact ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding,
    is_closed_range_inr X Y⟩

private theorem is_closed_embedding_inl (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inl : X ⟶ X ⨿ Y).base :=
  ⟨(coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, is_closed_range_inl X Y⟩

instance instQuasiCompactInl (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inl : X ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (is_closed_embedding_inl X Y).isCompact_preimage hU

private theorem is_closed_embedding_inr (X Y : Scheme.{u}) :
    Topology.IsClosedEmbedding ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
  ⟨(coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.toIsEmbedding, is_closed_range_inr X Y⟩

instance instQuasiCompactInr (X Y : Scheme.{u}) :
    QuasiCompact (coprod.inr : Y ⟶ X ⨿ Y) := by
  constructor
  intro U _ hU
  exact (is_closed_embedding_inr X Y).isCompact_preimage hU

section Indexed

variable {ι : Type u} (X : ι → Scheme.{u}) [HasCoproduct X]

theorem sigma_injections_ne_of_ne {i j : ι} (hij : i ≠ j) (x : ↥(X i)) (y : ↥(X j)) :
    (Sigma.ι X i).base x ≠ (Sigma.ι X j).base y := by
  intro h
  exact hij (congrArg Sigma.fst ((sigmaι_eq_iff X i j x y).mp h))

private def unionOfSummandRanges {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y] : (∐ Y).Opens :=
  ⟨⋃ i, Set.range ⇑(Sigma.ι Y i).base,
    isOpen_iUnion fun i => (Sigma.ι Y i).isOpenEmbedding.isOpen_range⟩

private theorem summand_range_subset_union {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (i : κ) : Set.range ⇑(Sigma.ι Y i).base ⊆ Set.range ⇑(unionOfSummandRanges Y).ι.base := by
  rw [Scheme.Opens.range_ι]
  intro z hz
  show z ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base
  exact Set.mem_iUnion.mpr ⟨i, hz⟩

private theorem surjective_base_of_right_inverse {A B : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ A)
    (hgh : g ≫ h = 𝟙 A) : Function.Surjective ⇑h.base := by
  intro x
  refine ⟨g.base x, ?_⟩
  have h1 := congrArg (fun m : A ⟶ A => m.base x) hgh
  simpa using h1

private theorem exists_summand_preimage {κ : Type u} (Y : κ → Scheme.{u}) [HasCoproduct Y]
    (x : ↥(∐ Y)) : ∃ (i : κ) (y : ↥(Y i)), (Sigma.ι Y i).base y = x := by
  have auxiliaryBlockCompatibility : (Sigma.desc fun i =>
      IsOpenImmersion.lift (unionOfSummandRanges Y).ι (Sigma.ι Y i) (summand_range_subset_union Y i)) ≫
        (unionOfSummandRanges Y).ι = 𝟙 (∐ Y) := by
    apply Sigma.hom_ext
    intro i
    have hfac := IsOpenImmersion.lift_fac (unionOfSummandRanges Y).ι (Sigma.ι Y i)
      (summand_range_subset_union Y i)
    simp [hfac]
  obtain ⟨w, hw⟩ := surjective_base_of_right_inverse _ _ auxiliaryBlockCompatibility x
  have hmem : x ∈ Set.range ⇑(unionOfSummandRanges Y).ι.base := ⟨w, hw⟩
  rw [Scheme.Opens.range_ι] at hmem
  have hMembership2 : x ∈ ⋃ i, Set.range ⇑(Sigma.ι Y i).base := hmem
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hMembership2
  exact ⟨i, y, hy⟩

theorem is_closed_range_sigma_injection (j : ι) : IsClosed (Set.range ⇑(Sigma.ι X j).base) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rw [Set.mem_compl_iff] at hx
  obtain ⟨i, y, rfl⟩ := exists_summand_preimage X x
  have hij : i ≠ j := by
    intro h
    subst h
    exact hx ⟨y, rfl⟩
  refine ⟨Set.range ⇑(Sigma.ι X i).base, ?_,
    (Sigma.ι X i).isOpenEmbedding.isOpen_range, Set.mem_range_self y⟩
  intro u hu
  obtain ⟨z, rfl⟩ := hu
  rw [Set.mem_compl_iff]
  intro hmem
  obtain ⟨w, hw⟩ := hmem
  exact sigma_injections_ne_of_ne X hij z w hw.symm

theorem is_closed_immersion_sigma_injection (j : ι) : IsClosedImmersion (Sigma.ι X j) := by
  constructor
  exact ⟨(Sigma.ι X j).isOpenEmbedding.toIsEmbedding, is_closed_range_sigma_injection X j⟩

instance instClosedImmersionSigmaInjection (j : ι) : IsClosedImmersion (Sigma.ι X j) :=
  is_closed_immersion_sigma_injection X j

private theorem closed_embedding_of_closed_range {κ : Type u} (Y : κ → Scheme.{u})
    [HasCoproduct Y] (j : κ) (hc : IsClosed (Set.range ⇑(Sigma.ι Y j).base)) :
    Topology.IsClosedEmbedding ⇑(Sigma.ι Y j).base :=
  ⟨(Sigma.ι Y j).isOpenEmbedding.toIsEmbedding, hc⟩

theorem quasi_compact_sigma_injection (j : ι) : QuasiCompact (Sigma.ι X j) := by
  constructor
  intro U _ hU
  exact (closed_embedding_of_closed_range X j (is_closed_range_sigma_injection X j)).isCompact_preimage hU

instance instQuasiCompactSigmaInjection (j : ι) : QuasiCompact (Sigma.ι X j) :=
  quasi_compact_sigma_injection X j

end Indexed

end SchemeGeometry
