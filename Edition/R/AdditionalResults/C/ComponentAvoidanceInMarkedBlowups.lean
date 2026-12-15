/- Reading edition
Uses the isomorphism away from the blowup center to show that controlled transforms
preserve avoidance of irreducible components and derives component avoidance for
resolution centers.
-/

import Mathlib
import R.AdditionalResults.B.BlowupIsomorphismOffCenter
import R.AdditionalResults.C.CartierSupportAvoidsComponents
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def DivisorSupportAvoidsComponents : Prop :=
  ∀ (X : Scheme.{u}) (D : X.IdealSheafData), isEffectiveCartierIdeal D →
    ∀ C ∈ irreducibleComponents (X : Type u), ¬ C ⊆ (D.support : Set (X : Type u))

theorem divisor_support_avoids_components : DivisorSupportAvoidsComponents.{u} :=
  fun _ _ hD _ hC => hD.component_not_subset_support hC

theorem support_avoids_components_comap_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : SupportContainsNoComponent I) : SupportContainsNoComponent (I.comap f.hom) :=
  CenterIsoTransport.support_no_component_comap_iso f I h

private theorem preirreducible_inter_open {α : Type u} [TopologicalSpace α] {T U : Set α}
    (hT : IsPreirreducible T) (hU : IsOpen U) : IsPreirreducible (T ∩ U) := by
  intro V W hV hW hNeV hInterNonempty
  obtain ⟨a, haMem9, haMem⟩ := hNeV
  obtain ⟨b, hbMem3, hbMem⟩ := hInterNonempty
  obtain ⟨x, hxMem, hx1, hx2⟩ :=
    hT (V ∩ U) (W ∩ U) (hV.inter hU) (hW.inter hU)
      ⟨a, haMem9.1, haMem, haMem9.2⟩ ⟨b, hbMem3.1, hbMem, hbMem3.2⟩
  exact ⟨x, ⟨hxMem, hx1.2⟩, hx1.1, hx2.1⟩

private theorem preirreducible_subtype_preimage {α : Type u} [TopologicalSpace α] {U V : Set α}
    (hVU : V ⊆ U) (hV : IsPreirreducible V) :
    IsPreirreducible ((Subtype.val : U → α) ⁻¹' V) := by
  intro O₁ O₂ hO1Open hO2Open h₁ h₂
  obtain ⟨G₁, hG₁, rfl⟩ := isOpen_induced_iff.mp hO1Open
  obtain ⟨G₂, hG₂, rfl⟩ := isOpen_induced_iff.mp hO2Open
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hxV, hx1, hx2⟩ := hV G₁ G₂ hG₁ hG₂ ⟨a.1, ha.1, ha.2⟩ ⟨b.1, hb.1, hb.2⟩
  exact ⟨⟨x, hVU hxV⟩, hxV, hx1, hx2⟩

private theorem exists_component_subset_of_open_lift {α : Type u} {β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (Uc : Set β) (hUc : IsOpen Uc)
    (g : ↥Uc → α) (hContinuous17 : Continuous g) (hgf : ∀ y, f (g y) = (y : β))
    (hgs : ∀ x, f x ∈ Uc → ∃ y, g y = x)
    (C : Set α) (hC : C ∈ irreducibleComponents α) (x₀ : α) (hx₀ : x₀ ∈ C) (hNotSupport : f x₀ ∈ Uc)
    (K : Set β) (hK : IsClosed K) (hCK : C ⊆ f ⁻¹' K) :
    ∃ T ∈ irreducibleComponents β, T ⊆ K := by
  have hCIrred : IsIrreducible C := hC.1
  have hPreimageOpen : IsOpen (f ⁻¹' Uc) := hUc.preimage hf
  have hInterNonempty : (C ∩ f ⁻¹' Uc).Nonempty := ⟨x₀, hx₀, hNotSupport⟩
  have hIrredInter : IsIrreducible (C ∩ f ⁻¹' Uc) :=
    ⟨hInterNonempty, preirreducible_inter_open hCIrred.2 hPreimageOpen⟩
  have hIrredImage : IsIrreducible (f '' (C ∩ f ⁻¹' Uc)) := hIrredInter.image f hf.continuousOn
  obtain ⟨T, hT, hCT⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hIrredImage
  have hTIrred : IsIrreducible T := hT.1
  have hfxT : f x₀ ∈ T := hCT ⟨x₀, ⟨hx₀, hNotSupport⟩, rfl⟩
  have hNonempty : (T ∩ Uc).Nonempty := ⟨f x₀, hfxT, hNotSupport⟩
  have hIrred6 : IsIrreducible (T ∩ Uc) := ⟨hNonempty, preirreducible_inter_open hTIrred.2 hUc⟩
  have hpre : IsIrreducible ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) :=
    ⟨⟨⟨f x₀, hNotSupport⟩, hfxT, hNotSupport⟩, preirreducible_subtype_preimage (fun y hy => hy.2) hIrred6.2⟩
  have hPreimageEq : f ⁻¹' (T ∩ Uc) = g '' ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hgs x hx.2
      refine ⟨y, ?_, hy⟩
      have h3 : f (g y) = (y : β) := hgf y
      rw [hy] at h3
      show (y : β) ∈ T ∩ Uc
      rw [← h3]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      show f (g y) ∈ T ∩ Uc
      rw [hgf y]
      exact hy
  have hPreIrred : IsIrreducible (f ⁻¹' (T ∩ Uc)) := by
    rw [hPreimageEq]
    exact hpre.image g hContinuous17.continuousOn
  have hWV : C ∩ f ⁻¹' Uc ⊆ f ⁻¹' (T ∩ Uc) := fun x hx => ⟨hCT ⟨x, hx, rfl⟩, hx.2⟩
  have hCClosure : C ⊆ closure (C ∩ f ⁻¹' Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen hCIrred.2 hPreimageOpen hInterNonempty
  have hPreSub : f ⁻¹' (T ∩ Uc) ⊆ C :=
    subset_closure.trans (hC.2 hPreIrred.closure (hCClosure.trans (closure_mono hWV)))
  have hVW : f ⁻¹' (T ∩ Uc) ⊆ C ∩ f ⁻¹' Uc := fun x hx => ⟨hPreSub hx, hx.2⟩
  have hInterSub : T ∩ Uc ⊆ K := by
    intro y hy
    have hx : g ⟨y, hy.2⟩ ∈ C ∩ f ⁻¹' Uc := by
      refine hVW ?_
      show f (g ⟨y, hy.2⟩) ∈ T ∩ Uc
      rw [hgf ⟨y, hy.2⟩]
      exact hy
    have h5 : f (g ⟨y, hy.2⟩) ∈ K := hCK hx.1
    rw [hgf ⟨y, hy.2⟩] at h5
    exact h5
  refine ⟨T, hT, ?_⟩
  have hd : T ⊆ closure (T ∩ Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen hTIrred.2 hUc hNonempty
  exact hd.trans (closure_minimal hInterSub hK)

private theorem comap_support_eq_preimage2 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = ⇑f.base ⁻¹' (I.support : Set ↥Y) := by
  ext x
  simp [Scheme.IdealSheafData.support_comap]

private theorem exists_inverse_off_blowup_center {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (hπ : isBlowup π Z) :
    ∃ g : ↥(((Z.support : Set ↥X))ᶜ) → ↥X', Continuous g ∧
      (∀ y, ⇑π.base (g y) = (y : ↥X)) ∧
      (∀ x : ↥X', ⇑π.base x ∈ ((Z.support : Set ↥X))ᶜ → ∃ y, g y = x) := by
  have := blowup_iso_off_center X X' π Z hπ
  have hHomInv : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥B), f.hom.base (f.inv.base z) = z := by
    intro A B f z
    simp
  have hInvHom : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥A), f.inv.base (f.hom.base z) = z := by
    intro A B f z
    simp
  let e := asIso (π ∣_ Z.support.compl)
  have hmem : ∀ y : ↥(((Z.support : Set ↥X))ᶜ), (y : ↥X) ∈ Z.support.compl := fun y => y.2
  have hcont : Continuous (⇑e.inv.base) := e.inv.continuous
  refine ⟨fun y => (e.inv.base ⟨(y : ↥X), hmem y⟩).1, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp
      (hcont.comp (continuous_subtype_val.subtype_mk hmem))
  · intro y
    have h1 : e.hom.base (e.inv.base ⟨(y : ↥X), hmem y⟩) = ⟨(y : ↥X), hmem y⟩ :=
      hHomInv _ _ e _
    have h2 := morphismRestrict_base_coe π Z.support.compl (e.inv.base ⟨(y : ↥X), hmem y⟩)
    show ⇑π.base (e.inv.base ⟨(y : ↥X), hmem y⟩).1 = (y : ↥X)
    rw [← h2]
    exact congrArg Subtype.val h1
  · intro x hx
    have hx' : x ∈ π ⁻¹ᵁ Z.support.compl := hx
    refine ⟨⟨⇑π.base x, hx⟩, ?_⟩
    have hb : e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme)
        = ⟨⇑π.base x, hmem ⟨⇑π.base x, hx⟩⟩ :=
      Subtype.ext (morphismRestrict_base_coe π Z.support.compl ⟨x, hx'⟩)
    have hc : e.inv.base (e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme))
        = ⟨x, hx'⟩ := hInvHom _ _ e _
    rw [hb] at hc
    exact congrArg Subtype.val hc

theorem controlled_transform_avoids_components (hCartier2 : DivisorSupportAvoidsComponents.{u})
    {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData) (hπ : isBlowup π Z) (m : ℕ)
    (I : X.IdealSheafData) (I' : X'.IdealSheafData)
    (hFactor40 : (Z.comap π) ^ m * I' = I.comap π)
    (hI : SupportContainsNoComponent I) : SupportContainsNoComponent I' := by
  rw [support_contains_no_component_iff] at hI ⊢
  intro C hC hsub
  have hCSupport : C ⊆ ((I.comap π).support : Set ↥X') := by
    intro x hx
    have h1 : stalkIdeal I' x ≠ ⊤ := (mem_support_iff_stalk_ne_top I' x).mp (hsub hx)
    refine (mem_support_iff_stalk_ne_top (I.comap π) x).mpr ?_
    rw [← hFactor40, stalk_ideal_mul]
    intro hcon
    have hle : stalkIdeal ((Z.comap π) ^ m) x * stalkIdeal I' x ≤ stalkIdeal I' x :=
      le_trans Ideal.mul_le_inf inf_le_right
    rw [hcon] at hle
    exact h1 (top_le_iff.mp hle)
  obtain ⟨x₀, hx0Mem, hx0NotMem⟩ := Set.not_subset.mp (hCartier2 X' (Z.comap π) hπ.1 C hC)
  have hNotSupport : ⇑π.base x₀ ∈ ((Z.support : Set ↥X))ᶜ := by
    intro hmem
    refine hx0NotMem ?_
    rw [comap_support_eq_preimage2 π Z]
    exact hmem
  have hCK : C ⊆ ⇑π.base ⁻¹' ((I.support : Set ↥X)) := by
    rw [← comap_support_eq_preimage2 π I]
    exact hCSupport
  obtain ⟨g, hContinuous17, hgf, hgs⟩ := exists_inverse_off_blowup_center π Z hπ
  obtain ⟨T, hTSub2, hTK⟩ :=
    exists_component_subset_of_open_lift (⇑π.base) π.continuous (((Z.support : Set ↥X))ᶜ)
      (Z.support.2.isOpen_compl) g hContinuous17 hgf hgs C hC x₀ hx0Mem hNotSupport
      ((I.support : Set ↥X)) I.support.2 hCK
  exact hI T hTSub2 hTK

namespace MarkedBlowupSequence

theorem ideal_not_contains_component (hCartier2 : DivisorSupportAvoidsComponents.{u})
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (s : T.Resolution3) :
    ∀ t : ℕ, t ≤ s.toBlowupSequence2.length → SupportContainsNoComponent (s.ideal t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [s.boundary5]
    exact support_avoids_components_comap_iso s.toBlowupSequence2.isoZero T.ideal hT.ideal_ne_zero
  | succ n ih =>
    intro hn
    have hlt : n < s.toBlowupSequence2.length := hn
    refine controlled_transform_avoids_components hCartier2 (s.toBlowupSequence2.stepMap2 n)
      (s.toBlowupSequence2.center n) (s.toBlowupSequence2.step_center_spec n hlt) T.mult
      (s.ideal n) (s.ideal (n + 1)) ?_ (ih (Nat.le_of_lt hlt))
    have he : exceptionalIdeal (s.toBlowupSequence2.stepMap2 n) (s.toBlowupSequence2.center n)
        = (s.toBlowupSequence2.center n).comap (s.toBlowupSequence2.stepMap2 n) := s.exceptional_eq_comap n
    rw [← he]
    exact s.idealStep n hlt

theorem resolution_centers_avoid_components (hCartier2 : DivisorSupportAvoidsComponents.{u})
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (s : T.Resolution3) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents := by
  intro i hi W hW hsub
  have hlt : i < s.toBlowupSequence2.length := hi
  have hnz := ideal_not_contains_component hCartier2 hT s i (Nat.le_of_lt hlt)
  rw [support_contains_no_component_iff] at hnz
  refine hnz W hW (hsub.trans ?_)
  intro x hx
  have h2 : x ∈ orderLocus (s.ideal i) T.mult := s.stepValid i hlt hx
  exact (mem_order_locus_one_iff (s.ideal i) x).mp
    (order_locus_antitone_threshold (s.ideal i) hT.one_le_mult h2)

end MarkedBlowupSequence

end SchemeGeometry

end
