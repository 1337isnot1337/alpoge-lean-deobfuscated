/- Reading edition
Proves that strict transforms commute with open restriction and identifies the transformed
defining ideal of a clopen part of a closed subscheme.
-/

import Mathlib
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.ClopenSchemeCoproductDecomposition
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem ideal_map_inf_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) (I J : Ideal R) :
    Ideal.map φ (I ⊓ J) = Ideal.map φ I ⊓ Ideal.map φ J := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).1
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).2
  · intro y hy
    obtain ⟨x, rfl⟩ := hφ.2 y
    obtain ⟨a, ha, hax⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).1
    obtain ⟨b, hb, hbx⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).2
    have haEqX : a = x := hφ.1 hax
    have hbEqX : b = x := hφ.1 hbx
    refine Ideal.mem_map_of_mem φ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
    · rwa [haEqX] at ha
    · rwa [hbEqX] at hb

private theorem bijective_app_le_image_open_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (S : A.Opens) (e : S ≤ f ⁻¹ᵁ (f ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE f (f ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE f (f ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' f S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem restrict_ideal_inf {Y : Scheme.{u}} (A B : Y.IdealSheafData) (U : Y.Opens) :
    restrictIdeal2 (A ⊓ B) U = restrictIdeal2 A U ⊓ restrictIdeal2 B U := by
  simp only [restrict_ideal_eq_comap]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hAffineImg : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
  have hpre : U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) = V.1 := U.ι.preimage_image_eq V.1
  have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := hpre.ge
  have hbij := bijective_app_le_image_open_immersion U.ι V.1 e
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  rw [Scheme.IdealSheafData.comap_ideal_eq_map (A ⊓ B) U.ι ⟨_, hAffineImg⟩ V e,
    Scheme.IdealSheafData.comap_ideal_eq_map A U.ι ⟨_, hAffineImg⟩ V e,
    Scheme.IdealSheafData.comap_ideal_eq_map B U.ι ⟨_, hAffineImg⟩ V e]
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  exact ideal_map_inf_of_bijective _ hbij _ _

theorem pushforward_comap_eq_of_clopen_support {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (U : Y.Opens) (hClosed28 : IsClosed (U : Set Y))
    (hDataZ : (Z.support : Set Y) ⊆ (U : Set Y)) :
    pushforwardIdeal U.ι (Z.comap U.ι) = Z := by
  have hmem : ∀ x : ↥Z.subscheme, x ∈ (Z.subschemeι ⁻¹ᵁ U) := by
    intro x
    have hx : Z.subschemeι.base x ∈ (Z.support : Set Y) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self x
    exact hDataZ hx
  have key : ∀ y : ↥Z.subscheme,
      y ∈ Set.range ⇑(Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)).base := by
    intro y
    rw [Scheme.Opens.range_ι]
    exact hmem y
  obtain ⟨e, he⟩ : ∃ e : Z.subscheme ⟶ (Z.subschemeι ⁻¹ᵁ U).toScheme,
      e ≫ Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) = 𝟙 Z.subscheme := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) (𝟙 Z.subscheme)
      (fun y _ => key y), ?_⟩
    exact IsOpenImmersion.lift_fac ..
  have h2 : Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ e = 𝟙 (Z.subschemeι ⁻¹ᵁ U).toScheme := by
    rw [← cancel_mono (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)), Category.assoc, he,
      Category.comp_id, Category.id_comp]
  have : IsIso (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) := ⟨⟨e, h2, he⟩⟩
  rw [pushforward_ideal_eq_ker2, ← ker_open_subscheme_eq_restricted_ker Z U,
    ker_eq_of_iso_factorization (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ Z.subschemeι) Z.subschemeι
      (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) rfl,
    Scheme.IdealSheafData.ker_subschemeι]

private theorem coe_comp_base {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    ⇑(a ≫ b).base = ⇑b.base ∘ ⇑a.base := by
  funext x
  simp

private theorem closed_embedding_clopen_immersion {S Y : Scheme.{u}} (f : S ⟶ Y)
    [IsClosedImmersion f] (U : S.Opens) (hU : IsClosed (U : Set S)) :
    Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base := by
  have hUClosedEmb : Topology.IsClosedEmbedding ⇑U.ι.base := by
    refine ⟨U.ι.isOpenEmbedding.toIsEmbedding, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hU
  rw [coe_comp_base]
  exact (Scheme.Hom.isClosedEmbedding f).comp hUClosedEmb

theorem support_ker_clopen_eq_image {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) :
    ((Scheme.Hom.ker (U.ι ≫ f)).support : Set Y) = ⇑f.base '' (U : Set S) := by
  have hce : Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base :=
    closed_embedding_clopen_immersion f U hU
  have : QuasiCompact (U.ι ≫ f) := by
    constructor
    intro V _ hV
    exact hce.isCompact_preimage hV
  have hrange : Set.range ⇑(U.ι ≫ f).base = ⇑f.base '' (U : Set S) := by
    rw [coe_comp_base, Set.range_comp, Scheme.Opens.range_ι]
  have hclosed : IsClosed (⇑f.base '' (U : Set S)) := by
    rw [← hrange]
    exact hce.isClosed_range
  have hClosureRange : closure (Set.range ⇑(U.ι ≫ f).base) = ⇑f.base '' (U : Set S) := by
    rw [hrange]
    exact hclosed.closure_eq
  rw [Scheme.Hom.support_ker]
  exact hClosureRange

private theorem range_comp_base_eq_image {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    Set.range ⇑(a ≫ b).base = ⇑b.base '' Set.range ⇑a.base := by
  rw [coe_comp_base, Set.range_comp]

private theorem quasi_compact_of_closed_embedding {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : Topology.IsClosedEmbedding ⇑g.base) : QuasiCompact g := by
  constructor
  intro V _ hV
  exact hg.isCompact_preimage hV

private theorem range_preimage_inclusion_of_le {S Y : Scheme.{u}} (f : S ⟶ Y) (U : S.Opens)
    (W : Y.Opens) (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base
      = Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base := by
  have h2 : (((U.ι ≫ f) ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme)
      = ⇑U.ι.base ⁻¹' ((f ⁻¹ᵁ W : S.Opens) : Set S) := rfl
  rw [range_comp_base_eq_image, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h2,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  refine Set.inter_eq_left.mpr ?_
  intro x hx
  exact hW hx

theorem restrict_ker_clopen_eq {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) (W : Y.Opens)
    (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    restrictIdeal2 (Scheme.Hom.ker (U.ι ≫ f)) W = restrictIdeal2 (Scheme.Hom.ker f) W := by
  have hfClosedEmb : Topology.IsClosedEmbedding ⇑f.base := Scheme.Hom.isClosedEmbedding f
  have hUClosedImm : IsClosedImmersion U.ι :=
    AlgebraicGeometry.Scheme.Opens.isClosedImmersion_of_closed U hU
  have hfQuasiCompact : QuasiCompact f := quasi_compact_of_closed_embedding f hfClosedEmb
  have hCompQuasiCompact3 : QuasiCompact (U.ι ≫ f) := by
    refine quasi_compact_of_closed_embedding _ ?_
    rw [coe_comp_base]
    exact hfClosedEmb.comp (Scheme.Hom.isClosedEmbedding U.ι)
  have hrange : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base
      = Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base :=
    (range_preimage_inclusion_of_le f U W hW).symm
  have hfac : ∀ e : (f ⁻¹ᵁ W).toScheme ⟶ ((U.ι ≫ f) ⁻¹ᵁ W).toScheme,
      e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) →
      e ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W := by
    intro e he
    have hCompIncl : (e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W)) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) := by
      rw [Category.assoc]
      exact he
    rw [← cancel_mono (Scheme.Opens.ι W), Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc, hCompIncl]
  have key : (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W :=
    hfac _ (IsOpenImmersion.isoOfRangeEq_hom_fac ..)
  rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, comap_ker_eq_restrict_ker (U.ι ≫ f) W,
    comap_ker_eq_restrict_ker f W]
  exact (ker_eq_of_iso_factorization (f ∣_ W) ((U.ι ≫ f) ∣_ W)
    (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom key).symm

theorem strict_transform_eq_of_restrict_eq {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z : Y.IdealSheafData) (W : Y.Opens) (A B : Y.IdealSheafData)
    (h : restrictIdeal2 A W = restrictIdeal2 B W) :
    restrictIdeal2 (strictTransformIdeal f Z A) (f ⁻¹ᵁ W)
      = restrictIdeal2 (strictTransformIdeal f Z B) (f ⁻¹ᵁ W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  have hA : restrictIdeal2 (strictTransformIdeal f Z A) (f ⁻¹ᵁ W)
      = strictTransformIdeal (f ∣_ W) (restrictIdeal2 Z W) (restrictIdeal2 A W) := by
    rw [restrict_strict_transform f Z A (f ⁻¹ᵁ W), hcomp,
      strict_transform_comp_open W (f ∣_ W) Z A]
  have hB : restrictIdeal2 (strictTransformIdeal f Z B) (f ⁻¹ᵁ W)
      = strictTransformIdeal (f ∣_ W) (restrictIdeal2 Z W) (restrictIdeal2 B W) := by
    rw [restrict_strict_transform f Z B (f ⁻¹ᵁ W), hcomp,
      strict_transform_comp_open W (f ∣_ W) Z B]
  rw [hA, hB, h]

private theorem ker_clopen_strict_transform_of_cover {S Y S₁ Y₁ : Scheme.{u}}
    [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁))
    (hKerEq15 : Scheme.Hom.ker ι₁ = strictTransformIdeal f Z (Scheme.Hom.ker ι))
    (W₁ W₂ : Y.Opens) (hcov : ∀ y : Y, y ∈ W₁ ∨ y ∈ W₂)
    (h₁ : (ι ⁻¹ᵁ W₁ : S.Opens) ≤ U)
    (h₂ : ∀ x : S, x ∈ U → ι.base x ∉ W₂) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = strictTransformIdeal f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have hbase : ∀ x : S₁, f.base (ι₁.base x) = ι.base (g.base x) := by
    intro x
    have hCompBaseF : (ι₁ ≫ f).base x = f.base (ι₁.base x) := by simp
    have hCompBaseIota : (g ≫ ι).base x = ι.base (g.base x) := by simp
    rw [← hCompBaseF, ← hCompBaseIota, hsq]
  have hPreimageLe3 : (ι₁ ⁻¹ᵁ (f ⁻¹ᵁ W₁) : S₁.Opens) ≤ (g ⁻¹ᵁ U : S₁.Opens) := by
    intro x hx
    have hx' : f.base (ι₁.base x) ∈ W₁ := hx
    rw [hbase x] at hx'
    have hmem : g.base x ∈ (ι ⁻¹ᵁ W₁ : S.Opens) := hx'
    exact h₁ hmem
  refine ext_of_restrict_cover_eq _ _
    (fun b : Bool => cond b (f ⁻¹ᵁ W₁) (f ⁻¹ᵁ W₂)) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    refine TopologicalSpace.Opens.mem_iSup.mpr ?_
    rcases hcov (f.base y) with hy | hy
    · exact ⟨true, hy⟩
    · exact ⟨false, hy⟩
  · intro b
    cases b with
    | false =>
      show restrictIdeal2 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂)
        = restrictIdeal2 (strictTransformIdeal f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₂)
      have t1 : restrictIdeal2 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂) = ⊤ := by
        refine (restrict_ideal_eq_top_iff _ _).mpr ?_
        intro y hy hmem
        have hMemSupport7 : y ∈ ((Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)).support : Set ↥Y₁) := hmem
        rw [support_ker_clopen_eq_image ι₁ (g ⁻¹ᵁ U) hU₁] at hMemSupport7
        obtain ⟨x, hxU, rfl⟩ := hMemSupport7
        have hMemU13 : g.base x ∈ U := hxU
        have hfy : f.base (ι₁.base x) ∈ W₂ := hy
        rw [hbase x] at hfy
        exact h₂ (g.base x) hMemU13 hfy
      have t2 : restrictIdeal2 (Scheme.Hom.ker (U.ι ≫ ι)) W₂ = ⊤ := by
        refine (restrict_ideal_eq_top_iff _ _).mpr ?_
        intro y hy hmem
        have hMemSupport7 : y ∈ ((Scheme.Hom.ker (U.ι ≫ ι)).support : Set ↥Y) := hmem
        rw [support_ker_clopen_eq_image ι U hU] at hMemSupport7
        obtain ⟨x, hxU, rfl⟩ := hMemSupport7
        have hMemU13 : x ∈ U := hxU
        exact h₂ x hMemU13 hy
      have hRestrictKerTop : restrictIdeal2 (Scheme.Hom.ker (U.ι ≫ ι)) W₂
          = restrictIdeal2 (⊤ : Y.IdealSheafData) W₂ := by
        rw [t2]
        exact (Scheme.IdealSheafData.comap_top ..).symm
      have htop : strictTransformIdeal f Z (⊤ : Y.IdealSheafData) = (⊤ : Y₁.IdealSheafData) := by
        refine le_antisymm le_top ?_
        have hle := comap_le_strict_transform f Z (⊤ : Y.IdealSheafData)
        rwa [Scheme.IdealSheafData.comap_top] at hle
      rw [t1, strict_transform_eq_of_restrict_eq f Z W₂ _ _ hRestrictKerTop, htop]
      exact (Scheme.IdealSheafData.comap_top ..).symm
    | true =>
      show restrictIdeal2 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₁)
        = restrictIdeal2 (strictTransformIdeal f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₁)
      have e1 := restrict_ker_clopen_eq ι₁ (g ⁻¹ᵁ U) hU₁ (f ⁻¹ᵁ W₁) hPreimageLe3
      have e2 := restrict_ker_clopen_eq ι U hU W₁ h₁
      rw [e1, hKerEq15, strict_transform_eq_of_restrict_eq f Z W₁ _ _ e2]

theorem ker_clopen_eq_strict_transform {S Y S₁ Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (hKerEq15 : Scheme.Hom.ker ι₁ = strictTransformIdeal f Z (Scheme.Hom.ker ι)) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = strictTransformIdeal f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have hClosedEmb : Topology.IsClosedEmbedding ⇑ι.base := Scheme.Hom.isClosedEmbedding ι
  have hinj : Function.Injective ⇑ι.base := hClosedEmb.toIsEmbedding.injective
  have hClosedCompl : IsClosed ((U : Set S)ᶜ) := isClosed_compl_iff.mpr U.isOpen
  have hImageClosed2 : IsClosed (⇑ι.base '' (U : Set S)) := hClosedEmb.isClosedMap _ hU
  have hImageComplClosed : IsClosed (⇑ι.base '' ((U : Set S)ᶜ)) := hClosedEmb.isClosedMap _ hClosedCompl
  have hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁) :=
    isOpen_compl_iff.mp (g ⁻¹ᵁ (⟨(U : Set S)ᶜ, hU.isOpen_compl⟩ : S.Opens)).isOpen
  refine ker_clopen_strict_transform_of_cover ι ι₁ g f hsq Z U hU hU₁ hKerEq15
    ⟨(⇑ι.base '' ((U : Set S)ᶜ))ᶜ, hImageComplClosed.isOpen_compl⟩
    ⟨(⇑ι.base '' (U : Set S))ᶜ, hImageClosed2.isOpen_compl⟩ ?_ ?_ ?_
  · intro y
    by_cases hy : y ∈ ⇑ι.base '' (U : Set S)
    · left
      obtain ⟨x, hxU, rfl⟩ := hy
      show ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ
      rintro ⟨x', hxMem5, hx'⟩
      have hx'U : x' ∈ (U : Set S) := by
        rw [hinj hx']
        exact hxU
      exact absurd hx'U hxMem5
    · right
      show y ∈ (⇑ι.base '' (U : Set S))ᶜ
      exact hy
  · intro x hx
    have hx' : ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ := hx
    by_contra hxU
    exact absurd (show ι.base x ∈ ⇑ι.base '' ((U : Set S)ᶜ) from ⟨x, hxU, rfl⟩) hx'
  · intro x hxU hmem
    have hMemSupport7 : ι.base x ∈ (⇑ι.base '' (U : Set S))ᶜ := hmem
    exact absurd (show ι.base x ∈ ⇑ι.base '' (U : Set S) from ⟨x, hxU, rfl⟩) hMemSupport7

theorem restrict_exceptional_eq_coord_ideal {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (Z : Y.IdealSheafData) (W : Y.Opens) :
    restrictIdeal2 (exceptionalIdeal f Z) (f ⁻¹ᵁ W)
      = exceptionalIdeal (f ∣_ W) (restrictIdeal2 Z W) := by
  show (Z.comap f).comap (Scheme.Opens.ι (f ⁻¹ᵁ W))
      = (Z.comap (Scheme.Opens.ι W)).comap (f ∣_ W)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    morphismRestrict_ι]

theorem restrict_strict_transform_ideal {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z D : Y.IdealSheafData) (W : Y.Opens) :
    restrictIdeal2 (strictTransformIdeal f Z D) (f ⁻¹ᵁ W)
      = strictTransformIdeal (f ∣_ W) (restrictIdeal2 Z W) (restrictIdeal2 D W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  rw [restrict_strict_transform f Z D (f ⁻¹ᵁ W), hcomp,
    strict_transform_comp_open W (f ∣_ W) Z D]

end SchemeGeometry
