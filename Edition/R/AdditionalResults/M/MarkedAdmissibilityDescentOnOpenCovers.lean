/- Reading edition
Descends ideal inclusions, smoothness and normal crossings along surjective locally open
immersions, then combines these results to establish marked admissibility for a
coefficient ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.F.FaithfullyFlatIdealSheafDescent
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

variable {A B C : Scheme.{u}}

def openImage (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) : B.Opens :=
  ⟨Set.range ⇑(W.ι ≫ γ).base, by
    have := h
    exact IsOpenImmersion.isOpen_range _⟩

theorem mem_open_image_iff (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (b : ↥B) : b ∈ openImage γ W h ↔ ∃ w : W.toScheme, (W.ι ≫ γ).base w = b :=
  Iff.rfl

theorem range_eq_open_image_range (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    Set.range ⇑(W.ι ≫ γ).base = Set.range ⇑(openImage γ W h).ι.base :=
  (Scheme.Opens.range_ι (openImage γ W h)).symm

noncomputable def openImageIso (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    W.toScheme ≅ (openImage γ W h).toScheme :=
  letI : IsOpenImmersion (W.ι ≫ γ) := h
  IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (openImage γ W h).ι (range_eq_open_image_range γ W h)

theorem open_image_iso_hom_comp_inclusion (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (openImageIso γ W h).hom ≫ (openImage γ W h).ι = W.ι ≫ γ := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  have hsub : Set.range ⇑(W.ι ≫ γ).base ⊆ Set.range ⇑(openImage γ W h).ι.base := by
    intro x hx
    rw [← range_eq_open_image_range γ W h]
    exact hx
  exact IsOpenImmersion.lift_fac (openImage γ W h).ι (W.ι ≫ γ) hsub

theorem open_image_iso_inv_comp_restriction (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (openImageIso γ W h).inv ≫ W.ι ≫ γ = (openImage γ W h).ι := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  show (IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (openImage γ W h).ι
      (range_eq_open_image_range γ W h)).inv ≫ W.ι ≫ γ = (openImage γ W h).ι
  simp

theorem open_image_iso_hom_comp_assoc (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (openImageIso γ W h).hom ≫ (openImage γ W h).ι ≫ f = W.ι ≫ γ ≫ f := by
  rw [← Category.assoc, open_image_iso_hom_comp_inclusion, Category.assoc]

theorem open_image_iso_inv_comp_assoc (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (openImageIso γ W h).inv ≫ W.ι ≫ γ ≫ f = (openImage γ W h).ι ≫ f := by
  have key : (openImageIso γ W h).inv ≫ W.ι ≫ γ = (openImage γ W h).ι := by
    rw [← open_image_iso_hom_comp_inclusion γ W h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hCompAssoc : (openImageIso γ W h).inv ≫ W.ι ≫ γ ≫ f
      = ((openImageIso γ W h).inv ≫ W.ι ≫ γ) ≫ f := by
    simp only [Category.assoc]
  rw [hCompAssoc, key]

theorem locally_open_of_open_immersion (γ : A ⟶ B) [IsOpenImmersion γ] :
    CoordinateCoverStage.IsLocallyOpenImmersion γ := by
  intro x
  refine ⟨⊤, ?_, ?_⟩
  · trivial
  · infer_instance

theorem locally_open_comp_source_iso {A' : Scheme.{u}} (e : A' ≅ A) (γ : A ⟶ B)
    (h : CoordinateCoverStage.IsLocallyOpenImmersion γ) :
    CoordinateCoverStage.IsLocallyOpenImmersion (e.hom ≫ γ) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h (e.hom.base x)
  have hOpenImm : IsOpenImmersion (U.ι ≫ γ) := hU
  have hOpenImmInv : IsOpenImmersion (U.ι ≫ e.inv) := inferInstance
  refine ⟨openImage e.inv U hOpenImmInv, ?_, ?_⟩
  · have hmem : e.hom.base x ∈ Set.range ⇑U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨u, hu⟩ := hmem
    refine (mem_open_image_iff e.inv U hOpenImmInv x).mpr ⟨u, ?_⟩
    have hc : (U.ι ≫ e.inv).base u = e.inv.base (U.ι.base u) := by simp
    have h1 : (e.hom ≫ e.inv).base x = e.inv.base (e.hom.base x) := by simp
    have h2 : (𝟙 A' : A' ⟶ A').base x = x := by simp
    have h0 : (e.hom ≫ e.inv).base x = (𝟙 A' : A' ⟶ A').base x := by rw [e.hom_inv_id]
    rw [hc, hu, ← h1, h0, h2]
  · have hCompEq : (openImage e.inv U hOpenImmInv).ι ≫ e.hom ≫ γ
        = (openImageIso e.inv U hOpenImmInv).inv ≫ U.ι ≫ γ := by
      rw [← open_image_iso_inv_comp_restriction e.inv U hOpenImmInv]
      simp
    rw [hCompEq]
    have : IsOpenImmersion (openImageIso e.inv U hOpenImmInv).inv := inferInstance
    infer_instance

theorem exists_open_image_mem_of_surjective (γ : A ⟶ B)
    (hγ : CoordinateCoverStage.IsLocallyOpenImmersion γ) [AlgebraicGeometry.Surjective γ]
    (b : ↥B) :
    ∃ (U : A.Opens) (hU : IsOpenImmersion (U.ι ≫ γ)), b ∈ openImage γ U hU := by
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) b
  obtain ⟨U, haU, hU⟩ := hγ a
  have hmem : a ∈ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haU
  obtain ⟨w, hw⟩ := hmem
  refine ⟨U, hU, (mem_open_image_iff γ U hU b).mpr ⟨w, ?_⟩⟩
  have h1 : (U.ι ≫ γ).base w = γ.base (U.ι.base w) := by simp
  rw [h1, hw, ha]

private theorem le_of_map_le_of_left_inverse {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (ψ' : S →+* R) (hinv : ∀ x, ψ' (ψ x) = x) {A C : Ideal R}
    (hle : A.map ψ ≤ C.map ψ) : A ≤ C := by
  intro a ha
  have h1 : ψ a ∈ C.map ψ := hle (Ideal.mem_map_of_mem ψ ha)
  have h2 : ψ' (ψ a) ∈ (C.map ψ).map ψ' := Ideal.mem_map_of_mem ψ' h1
  rw [hinv a, Ideal.map_map] at h2
  have h3 : ψ'.comp ψ = RingHom.id R := RingHom.ext hinv
  rw [h3, Ideal.map_id] at h2
  exact h2

private theorem span_eq_top_of_basic_open_cover {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (S : Set Γ(X, V))
    (hcov : ∀ x : ↥X, x ∈ V → ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, V))) ?_
  intro x hx
  obtain ⟨f, hfMem, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hfMem⟩, hxf⟩

private theorem restrict_le_of_restrict_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    {V W : X.Opens} (hVW : V ≤ W) (hIJ : I.comap W.ι ≤ J.comap W.ι) :
    I.comap V.ι ≤ J.comap V.ι := by
  have hsub : Set.range ⇑V.ι.base ⊆ Set.range ⇑W.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hVW
  have hfac : IsOpenImmersion.lift W.ι V.ι hsub ≫ W.ι = V.ι :=
    IsOpenImmersion.lift_fac W.ι V.ι hsub
  have h1 : (I.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = I.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  have h2 : (J.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = J.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  rw [← h1, ← h2]
  exact Scheme.IdealSheafData.comap_mono _ hIJ

private theorem ideal_le_of_comap_inclusion_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.affineOpens)
    (hc : I.comap (V : X.Opens).ι ≤ J.comap (V : X.Opens).ι) :
    I.ideal V ≤ J.ideal V := by
  have : IsAffine (V : X.Opens).toScheme := V.2
  have hImageAffine : IsAffineOpen ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) := by
    rw [Scheme.Opens.ι_image_top]
    exact V.2
  have e : (⊤ : (V : X.Opens).toScheme.Opens)
      ≤ (V : X.Opens).ι ⁻¹ᵁ ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have hV : V = (⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), hImageAffine⟩ : X.affineOpens) :=
    Subtype.ext (Scheme.Opens.ι_image_top _).symm
  have hI := Scheme.IdealSheafData.comap_ideal_eq_map I (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), hImageAffine⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hComapSpec := Scheme.IdealSheafData.comap_ideal_eq_map J (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), hImageAffine⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hle : (I.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
      ≤ (J.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ :=
    hc ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
  rw [hI, hComapSpec] at hle
  have happ : ((V : X.Opens).ι).appLE
        ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens))
        (⊤ : (V : X.Opens).toScheme.Opens) e
      = (((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  rw [happ] at hle
  rw [hV]
  refine le_of_map_le_of_left_inverse _
    ((((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv.hom) ?_ hle
  intro x
  have hxx : ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have h2 : (((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv).hom x = x := by
    rw [hxx]; simp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

private theorem exists_pow_smul_mem_of_basic_open {X : Scheme.{u}} (V : X.affineOpens)
    (C : Ideal Γ(X, (V : X.Opens))) (f a : Γ(X, (V : X.Opens)))
    (hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom C) :
    ∃ n : ℕ, f ^ n • a ∈ C := by
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f))
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)] at hmem
  obtain ⟨⟨⟨c, hc⟩, ⟨m, hm⟩⟩, heq⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  have heq' : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) (a * m)
      = (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) c := by
    simpa using heq
  obtain ⟨d, hd⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp heq'
  obtain ⟨j, hj⟩ := d.2
  have hj' : f ^ j = (d : Γ(X, (V : X.Opens))) := hj
  refine ⟨j + k, ?_⟩
  have hmul : f ^ (j + k) * a = (d : Γ(X, (V : X.Opens))) * c := by
    rw [pow_add, hj', hk', mul_assoc, mul_comm m a]
    exact hd
  rw [smul_eq_mul, hmul]
  exact Ideal.mul_mem_left _ _ hc

theorem ideal_le_of_open_cover {ι : Type v} (U : ι → B.Opens)
    (hU : ∀ b : ↥B, ∃ i, b ∈ U i) (J K : B.IdealSheafData)
    (h : ∀ i, J.comap (U i).ι ≤ K.comap (U i).ι) : J ≤ K := by
  show ∀ V : B.affineOpens, J.ideal V ≤ K.ideal V
  intro V a ha
  have hVAffine : IsAffineOpen (V : B.Opens) := V.2
  have hSpanTop : Ideal.span {f : Γ(B, (V : B.Opens)) | ∃ i, B.basicOpen f ≤ U i} = ⊤ := by
    refine span_eq_top_of_basic_open_cover hVAffine _ ?_
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨f, hBasicLe9, hxf⟩ :=
      AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le hVAffine (⟨x, hi⟩ : ↥(U i)) hx
    exact ⟨f, ⟨i, hBasicLe9⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (K.ideal V) _ hSpanTop a ?_
  rintro ⟨f, i, hBasicLe9⟩
  have hcomap : J.comap (B.basicOpen f).ι ≤ K.comap (B.basicOpen f).ι :=
    restrict_le_of_restrict_le hBasicLe9 (h i)
  have hIdealLe : J.ideal (B.affineBasicOpen f) ≤ K.ideal (B.affineBasicOpen f) :=
    ideal_le_of_comap_inclusion_le (B.affineBasicOpen f) hcomap
  have ha' : (B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom a
      ∈ J.ideal (B.affineBasicOpen f) := by
    rw [← J.map_ideal_basicOpen V f]
    exact Ideal.mem_map_of_mem _ ha
  have ha'' := hIdealLe ha'
  rw [← K.map_ideal_basicOpen V f] at ha''
  exact exists_pow_smul_mem_of_basic_open V (K.ideal V) f a ha''

private theorem comap_hom_comap_inv3 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem ideal_le_of_locally_open_comap_le (γ : A ⟶ B)
    (hγ : CoordinateCoverStage.IsLocallyOpenImmersion γ) [AlgebraicGeometry.Surjective γ]
    (J K : B.IdealSheafData) (h : J.comap γ ≤ K.comap γ) : J ≤ K := by
  refine ideal_le_of_open_cover
    (fun p : { U : A.Opens // IsOpenImmersion (U.ι ≫ γ) } => openImage γ p.1 p.2) ?_ J K ?_
  · intro b
    obtain ⟨U, hU, hb⟩ := exists_open_image_mem_of_surjective γ hγ b
    exact ⟨⟨U, hU⟩, hb⟩
  · rintro ⟨W, hW⟩
    show J.comap (openImage γ W hW).ι ≤ K.comap (openImage γ W hW).ι
    have key : ∀ L : B.IdealSheafData,
        (L.comap (openImage γ W hW).ι).comap (openImageIso γ W hW).hom
          = (L.comap γ).comap W.ι := by
      intro L
      rw [← Scheme.IdealSheafData.comap_comp, open_image_iso_hom_comp_inclusion,
        ← Scheme.IdealSheafData.comap_comp]
    have h1 : (J.comap (openImage γ W hW).ι).comap (openImageIso γ W hW).hom
        ≤ (K.comap (openImage γ W hW).ι).comap (openImageIso γ W hW).hom := by
      rw [key J, key K]
      exact Scheme.IdealSheafData.comap_mono W.ι h
    have h2 : ((J.comap (openImage γ W hW).ι).comap (openImageIso γ W hW).hom).comap
          (openImageIso γ W hW).inv
        ≤ ((K.comap (openImage γ W hW).ι).comap (openImageIso γ W hW).hom).comap
          (openImageIso γ W hW).inv :=
      Scheme.IdealSheafData.comap_mono (openImageIso γ W hW).inv h1
    rwa [comap_hom_comap_inv3, comap_hom_comap_inv3] at h2

private theorem smooth_comp_open_inclusion {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth (U.ι ≫ g) := by
  have : AlgebraicGeometry.Smooth g := hg
  infer_instance

private theorem smooth_of_comp_source_iso {X Y Z : Scheme.{u}} (e : X ≅ Y) (k : Y ⟶ Z)
    (hk : AlgebraicGeometry.Smooth (e.hom ≫ k)) : AlgebraicGeometry.Smooth k := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ k) := hk
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ k) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2

theorem smooth_of_surjective_locally_open {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : CoordinateCoverStage.IsLocallyOpenImmersion γ)
    (h : AlgebraicGeometry.Smooth (γ ≫ f)) : AlgebraicGeometry.Smooth f := by
  choose U hU hmem using fun b : ↥B => exists_open_image_mem_of_surjective γ hγ b
  have htop : (⨆ b : ↥B, openImage γ (U b) (hU b)) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hmem x⟩
  have hSmoothCover : ∀ b : ↥B, AlgebraicGeometry.Smooth ((openImage γ (U b) (hU b)).ι ≫ f) := by
    intro b
    refine smooth_of_comp_source_iso (openImageIso γ (U b) (hU b))
      ((openImage γ (U b) (hU b)).ι ≫ f) ?_
    rw [open_image_iso_hom_comp_assoc γ (U b) (hU b) f]
    exact smooth_comp_open_inclusion (U b) (γ ≫ f) h
  exact IsZariskiLocalAtSource.of_iSup_eq_top _ htop hSmoothCover

private theorem locally_open_pullback_snd {X Y W : Scheme.{u}} (g : X ⟶ Y)
    (hg : CoordinateCoverStage.IsLocallyOpenImmersion g) (t : W ⟶ Y) :
    CoordinateCoverStage.IsLocallyOpenImmersion (Limits.pullback.snd g t) := by
  intro x
  obtain ⟨V, hxV, hV⟩ := hg ((Limits.pullback.fst g t).base x)
  have : IsOpenImmersion (V.ι ≫ g) := hV
  refine ⟨(Limits.pullback.fst g t) ⁻¹ᵁ V, hxV, ?_⟩
  have hsq : CategoryTheory.IsPullback
      (Limits.pullback.fst g t ∣_ V)
      (((Limits.pullback.fst g t) ⁻¹ᵁ V).ι ≫ Limits.pullback.snd g t)
      (V.ι ≫ g) t :=
    (AlgebraicGeometry.isPullback_morphismRestrict (Limits.pullback.fst g t) V).paste_vert
      (CategoryTheory.IsPullback.of_hasPullback g t)
  rw [← hsq.isoPullback_hom_snd]
  infer_instance

theorem subscheme_smooth_of_locally_open {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    (Z : B.IdealSheafData)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : CoordinateCoverStage.IsLocallyOpenImmersion γ)
    (h : AlgebraicGeometry.Smooth ((Z.comap γ).subschemeι ≫ γ ≫ f)) :
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
  have h1 : AlgebraicGeometry.Smooth (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) := by
    refine smooth_of_comp_source_iso (Z.comapIso γ)
      (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) ?_
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst Z γ]
    exact h
  have h2 : AlgebraicGeometry.Smooth
      (Limits.pullback.snd γ Z.subschemeι ≫ Z.subschemeι ≫ f) := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact h1
  exact smooth_of_surjective_locally_open (Limits.pullback.snd γ Z.subschemeι) (Z.subschemeι ≫ f)
    (locally_open_pullback_snd γ hγ Z.subschemeι) h2

private theorem open_image_chart_comp_projection {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m) :
    ((openImageIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ affineSpaceProjection2 k m
      = (openImage γ W hW).ι ≫ q := by
  have h1 : (X.homOfLE hWV ≫ c.map) ≫ affineSpaceProjection2 k m = W.ι ≫ γ ≫ q := by
    calc (X.homOfLE hWV ≫ c.map) ≫ affineSpaceProjection2 k m
        = X.homOfLE hWV ≫ c.map ≫ affineSpaceProjection2 k m := Category.assoc _ _ _
      _ = X.homOfLE hWV ≫ V.ι ≫ γ ≫ q := by rw [c.map_comp2]
      _ = (X.homOfLE hWV ≫ V.ι) ≫ γ ≫ q := (Category.assoc _ _ _).symm
      _ = W.ι ≫ γ ≫ q := by rw [Scheme.homOfLE_ι]
  calc ((openImageIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ affineSpaceProjection2 k m
      = (openImageIso γ W hW).inv ≫ (X.homOfLE hWV ≫ c.map) ≫ affineSpaceProjection2 k m := by
        simp only [Category.assoc]
    _ = (openImageIso γ W hW).inv ≫ W.ι ≫ γ ≫ q := by rw [h1]
    _ = (openImage γ W hW).ι ≫ q := open_image_iso_inv_comp_assoc γ W hW q

private theorem open_image_chart_etale {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m) :
    AlgebraicGeometry.Etale ((openImageIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.etale2
  have : IsOpenImmersion (openImageIso γ W hW).inv := inferInstance
  infer_instance

private noncomputable def openImageChart {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m) :
    EtaleCoordinateChart q (openImage γ W hW) m where
  map := (openImageIso γ W hW).inv ≫ X.homOfLE hWV ≫ c.map
  map_comp2 := open_image_chart_comp_projection q γ hWV hW c
  etale2 := open_image_chart_etale q γ hWV hW c

private theorem open_image_chart_coordinate_ideal {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : EtaleCoordinateChart (γ ≫ q) V m)
    (T : Finset (Fin m)) :
    (openImageChart q γ hWV hW c).coordinateIdeal T
      = ((c.coordinateIdeal T).comap (X.homOfLE hWV)).comap (openImageIso γ W hW).inv := by
  have e1 : ((c.coordinateIdeal T).comap (X.homOfLE hWV)).comap (openImageIso γ W hW).inv
      = (c.coordinateIdeal T).comap ((openImageIso γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : (c.coordinateIdeal T).comap ((openImageIso γ W hW).inv ≫ X.homOfLE hWV)
      = (coordinateSubspaceIdeal k m T).comap
          (((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map) := by
    rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
  have stalkEquiv : (coordinateSubspaceIdeal k m T).comap
        (((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map)
      = (openImageChart q γ hWV hW c).coordinateIdeal T :=
    congrArg (fun g => (coordinateSubspaceIdeal k m T).comap g)
      (Category.assoc (openImageIso γ W hW).inv (X.homOfLE hWV) c.map)
  exact ((e1.trans e2).trans stalkEquiv).symm

private theorem restrict_ideal_open_image {X Y : Scheme.{u}} (γ : X ⟶ Y) {V W : X.Opens}
    (hWV : W ≤ V) (hW : IsOpenImmersion (W.ι ≫ γ)) (J : Y.IdealSheafData) :
    restrictIdeal2 J (openImage γ W hW)
      = ((restrictIdeal2 (J.comap γ) V).comap (X.homOfLE hWV)).comap
          (openImageIso γ W hW).inv := by
  have hcomp : (((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
      = (openImage γ W hW).ι := by
    calc (((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
        = (openImageIso γ W hW).inv ≫ (X.homOfLE hWV ≫ V.ι) ≫ γ := by
          simp only [Category.assoc]
      _ = (openImageIso γ W hW).inv ≫ W.ι ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = (openImage γ W hW).ι := open_image_iso_inv_comp_restriction γ W hW
  have e1 : (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (openImageIso γ W hW).inv
      = ((J.comap γ).comap V.ι).comap ((openImageIso γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : ((J.comap γ).comap V.ι).comap ((openImageIso γ W hW).inv ≫ X.homOfLE hWV)
      = (J.comap γ).comap (((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have stalkEquiv : (J.comap γ).comap (((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι)
      = J.comap ((((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have hComapEq : J.comap ((((openImageIso γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ)
      = J.comap (openImage γ W hW).ι := by rw [hcomp]
  show J.comap (openImage γ W hW).ι
      = (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (openImageIso γ W hW).inv
  exact ((e1.trans e2).trans (stalkEquiv.trans hComapEq)).symm

theorem normal_crossings_of_locally_open {k : Type u} [Field k] (p : B ⟶ Spec (CommRingCat.of k))
    (γ : A ⟶ B) [AlgebraicGeometry.Surjective γ]
    (hγ : CoordinateCoverStage.IsLocallyOpenImmersion γ)
    (Z : B.IdealSheafData) (L : List B.IdealSheafData)
    (h : CenterHasNormalCrossings (γ ≫ p) (Z.comap γ) (L.map (fun D => D.comap γ))) :
    CenterHasNormalCrossings p Z L := by
  intro x hx
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) x
  have haMemSupport : a ∈ (Z.comap γ).support := by
    rw [← one_le_order_at_iff_mem_support]
    refine le_trans ?_ (order_at_le_order_at_comap γ Z a)
    rw [ha]
    exact (one_le_order_at_iff_mem_support Z x).mpr hx
  obtain ⟨V, haMemV, m, c, hChartSpec, S, hinj, hnone, hsome, hSCond⟩ := h a haMemSupport
  obtain ⟨openNbhd, haMemU, hOpenImm2⟩ := hγ a
  have hRestrictOpenImmersion2 : IsOpenImmersion (openNbhd.ι ≫ γ) := hOpenImm2
  have hWV : V ⊓ openNbhd ≤ V := inf_le_left
  have hWU : V ⊓ openNbhd ≤ openNbhd := inf_le_right
  have haMemInter : a ∈ V ⊓ openNbhd := ⟨haMemV, haMemU⟩
  have hCompEq3 : (V ⊓ openNbhd).ι ≫ γ = A.homOfLE hWU ≫ openNbhd.ι ≫ γ := by
    calc (V ⊓ openNbhd).ι ≫ γ = (A.homOfLE hWU ≫ openNbhd.ι) ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = A.homOfLE hWU ≫ openNbhd.ι ≫ γ := Category.assoc _ _ _
  have hW : IsOpenImmersion ((V ⊓ openNbhd).ι ≫ γ) := by
    rw [hCompEq3]
    infer_instance
  have hmem : a ∈ Set.range ⇑(V ⊓ openNbhd).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haMemInter
  obtain ⟨w, hw⟩ := hmem
  have hxP : x ∈ openImage γ (V ⊓ openNbhd) hW := by
    refine (mem_open_image_iff γ (V ⊓ openNbhd) hW x).mpr ⟨w, ?_⟩
    have hc : ((V ⊓ openNbhd).ι ≫ γ).base w = γ.base ((V ⊓ openNbhd).ι.base w) := by simp
    rw [hc, hw, ha]
  have hlen : (L.map (fun D => D.comap γ)).length = L.length := by simp
  refine ⟨openImage γ (V ⊓ openNbhd) hW, hxP, m, openImageChart p γ hWV hW c, hChartSpec, S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htMem
    exact hinj i (by rw [hlen]; exact hi) j (by rw [hlen]; exact hj) t hti htMem
  · intro i hi hni
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hnone i hi' hni
    rw [h2] at h1
    rw [restrict_ideal_open_image γ hWV hW (L[i]'hi), h1, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_top]
  · intro i hi t hti
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hsome i hi' t hti
    rw [h2] at h1
    rw [restrict_ideal_open_image γ hWV hW (L[i]'hi), h1, open_image_chart_coordinate_ideal]
  · rw [restrict_ideal_open_image γ hWV hW Z, hSCond, open_image_chart_coordinate_ideal]

private theorem smooth_proj_comp {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : MarkedBlowupSequenceData p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.proj_succ j, Category.assoc]
      rw [he]
      exact smooth_blowup_of_normal_crossings (t.component_union_has_normal_crossings j hj) (t.stepSpec j hj)

private theorem stage_comparison_comp_proj {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (t : MarkedBlowupSequenceData q (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.stageComparison2 D i hi ≫ d.proj i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [BlowupSequenceData.proj_zero3, t.proj_zero]
      exact t.stage_comparison_zero D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.stageComparison2 D (j + 1) hi ≫ d.map j = t.map j ≫ t.stageComparison2 D j (le_of_lt hj) :=
        t.stage_comparison_comm D j hj
      have h2 : t.stageComparison2 D j (le_of_lt hj) ≫ d.proj j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.stageComparison2 D (j + 1) hi ≫ d.proj (j + 1)
          = t.stageComparison2 D (j + 1) hi ≫ d.map j ≫ d.proj j := by rw [BlowupSequenceData.proj_succ]
        _ = (t.stageComparison2 D (j + 1) hi ≫ d.map j) ≫ d.proj j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.stageComparison2 D j (le_of_lt hj)) ≫ d.proj j := by rw [h1]
        _ = t.map j ≫ t.stageComparison2 D j (le_of_lt hj) ≫ d.proj j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.proj_succ j]

private theorem controlled_ideal_le_center_pow {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (t : MarkedBlowupSequenceData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      CoordinateCoverStage.IsLocallyOpenImmersion (D.comp i (t.le_principalization_length hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.controlledIdeal I m i).comap (t.stageComparison2 D i (le_of_lt hi))) :
    d.controlledIdeal I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := smooth_proj_comp t i (le_of_lt hi)
  have hIdealLePow : t.ideal i ≤ t.center i ^ m :=
    le_center_pow_of_order_locus (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.component_union_has_normal_crossings i hi) m (t.stepValid i hi)
  have : AlgebraicGeometry.Surjective (t.stageComparison2 D i (le_of_lt hi)) :=
    t.surjective_stage_comparison D i (le_of_lt hi)
  have hc : (d.center i).comap (t.stageComparison2 D i (le_of_lt hi)) = t.center i :=
    (t.center_eq_comap_stage_comparison D i hi).symm
  refine ideal_le_of_locally_open_comap_le (t.stageComparison2 D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.controlledIdeal I m i).comap (t.stageComparison2 D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := hIdealLePow
    _ = ((d.center i).comap (t.stageComparison2 D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.stageComparison2 D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.comap_pow (d.center i) (t.stageComparison2 D i (le_of_lt hi)) m).symm

private theorem ideal_eq_comap_controlled_ideal {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (t : MarkedBlowupSequenceData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (hNoetherian5 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      CoordinateCoverStage.IsLocallyOpenImmersion (D.comp i (t.le_principalization_length hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.controlledIdeal I m i).comap (t.stageComparison2 D i hi) := by
  have hlen : t.length = d.length := t.length_eq_of_pullback_data D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.stageComparison2 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.stage_comparison_zero D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.boundary5
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.stageComparison2 D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.stageComparison2 D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.controlledIdeal I m 0).comap (t.stageComparison2 D 0 hi) := by rw [BlowupSequenceData.controlledIdeal_zero]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hIdealComap : t.ideal j = (d.controlledIdeal I m j).comap (t.stageComparison2 D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.controlledIdeal I m j ≤ d.center j ^ m :=
        controlled_ideal_le_center_pow t D hcomp j hj hIdealComap
      have hjLt : j < d.length := by rw [← hlen]; exact hj
      have hSuccLe2 : j + 1 ≤ d.length := hjLt
      have : IsLocallyNoetherian (d.obj (j + 1)) := hNoetherian5 (j + 1) hSuccLe2
      obtain ⟨B, hB, -⟩ := blowup_exists_unique_pow_quotient (d.map j) (d.center j)
        (d.controlledIdeal I m j) m (d.stepSpec j hjLt) hle
      have hExcProd : exceptionalIdeal (d.map j) (d.center j) ^ m * d.controlledIdeal I m (j + 1)
          = (d.controlledIdeal I m j).comap (d.map j) := d.exceptional_pow_mul_controlledIdeal_succ I m j ⟨B, hB⟩
      have hStageComm : t.stageComparison2 D (j + 1) hi ≫ d.map j = t.map j ≫ t.stageComparison2 D j (le_of_lt hj) :=
        t.stage_comparison_comm D j hj
      have hCenterComap : exceptionalIdeal (t.map j) (t.center j)
          = (exceptionalIdeal (d.map j) (d.center j)).comap (t.stageComparison2 D (j + 1) hi) :=
        t.exceptional_ideal_eq_comap2 D j hj
      have key : exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = exceptionalIdeal (t.map j) (t.center j) ^ m *
              (d.controlledIdeal I m (j + 1)).comap (t.stageComparison2 D (j + 1) hi) := by
        calc exceptionalIdeal (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.idealStep j hj
          _ = ((d.controlledIdeal I m j).comap (t.stageComparison2 D j (le_of_lt hj))).comap (t.map j) := by
              rw [hIdealComap]
          _ = (d.controlledIdeal I m j).comap (t.map j ≫ t.stageComparison2 D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.controlledIdeal I m j).comap (t.stageComparison2 D (j + 1) hi ≫ d.map j) := by rw [hStageComm]
          _ = ((d.controlledIdeal I m j).comap (d.map j)).comap (t.stageComparison2 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (exceptionalIdeal (d.map j) (d.center j) ^ m *
                d.controlledIdeal I m (j + 1)).comap (t.stageComparison2 D (j + 1) hi) := by rw [hExcProd]
          _ = (exceptionalIdeal (d.map j) (d.center j) ^ m).comap (t.stageComparison2 D (j + 1) hi) *
                (d.controlledIdeal I m (j + 1)).comap (t.stageComparison2 D (j + 1) hi) :=
              Scheme.IdealSheafData.comap_mul _ _ _
          _ = ((exceptionalIdeal (d.map j) (d.center j)).comap (t.stageComparison2 D (j + 1) hi)) ^ m *
                (d.controlledIdeal I m (j + 1)).comap (t.stageComparison2 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_pow]
          _ = exceptionalIdeal (t.map j) (t.center j) ^ m *
                (d.controlledIdeal I m (j + 1)).comap (t.stageComparison2 D (j + 1) hi) := by rw [hCenterComap]
      exact pow_mul_left_cancel_of_principal
        (exceptionalIdeal_isLocallyPrincipal (t.stepSpec j hj)) m key

private theorem marked_admissible_of_locally_open {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : BlowupSequenceData X)
    (t : MarkedBlowupSequenceData (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (hNoetherian5 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hStep67 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      CoordinateCoverStage.IsLocallyOpenImmersion (D.comp i (t.le_principalization_length hi))) :
    d.MarkedAdmissible p I m E := by
  have hlen : t.length = d.length := t.length_eq_of_pullback_data D
  have hIdealComapAll : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.controlledIdeal I m i).comap (t.stageComparison2 D i hi) :=
    ideal_eq_comap_controlled_ideal t D hNoetherian5 hcomp
  have hle : ∀ i : ℕ, i < t.length → d.controlledIdeal I m i ≤ d.center i ^ m := by
    intro i hi
    exact controlled_ideal_le_center_pow t D hcomp i hi (hIdealComapAll i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hComapEq8
    have hi : i < t.length := by rw [hlen]; exact hComapEq8
    have hSuccLe : i + 1 ≤ d.length := hComapEq8
    have : IsLocallyNoetherian (d.obj (i + 1)) := hNoetherian5 (i + 1) hSuccLe
    obtain ⟨B, hB, -⟩ := blowup_exists_unique_pow_quotient (d.map i) (d.center i)
      (d.controlledIdeal I m i) m (d.stepSpec i hComapEq8) (hle i hi)
    exact ⟨B, hB⟩
  · intro i hComapEq8
    have hi : i < t.length := by rw [hlen]; exact hComapEq8
    exact support_subset_order_locus_of_le_pow (d.center i) (d.controlledIdeal I m i) m (hle i hi)
  · intro i hComapEq8
    have hi : i < t.length := by rw [hlen]; exact hComapEq8
    have : AlgebraicGeometry.Surjective (t.stageComparison2 D i (le_of_lt hi)) :=
      t.surjective_stage_comparison D i (le_of_lt hi)
    refine subscheme_smooth_of_locally_open (t.stageComparison2 D i (le_of_lt hi)) (d.proj i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.stageComparison2 D i (le_of_lt hi)) = t.center i :=
      (t.center_eq_comap_stage_comparison D i hi).symm
    have hpr : t.stageComparison2 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, stage_comparison_comp_proj t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.smooth_component_union_center i hi
  · intro i hComapEq8
    have hi : i < t.length := by rw [hlen]; exact hComapEq8
    have : AlgebraicGeometry.Surjective (t.stageComparison2 D i (le_of_lt hi)) :=
      t.surjective_stage_comparison D i (le_of_lt hi)
    refine normal_crossings_of_locally_open (d.proj i ≫ p) (t.stageComparison2 D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.boundaryList2 E i) ?_
    have hc : (d.center i).comap (t.stageComparison2 D i (le_of_lt hi)) = t.center i :=
      (t.center_eq_comap_stage_comparison D i hi).symm
    have hb : (d.boundaryList2 E i).map (fun A => A.comap (t.stageComparison2 D i (le_of_lt hi))) = t.boundary i :=
      (t.boundary_eq_map_comap_of_flat D hNoetherian5 hStep67 i (le_of_lt hi)).symm
    have hpr : t.stageComparison2 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, stage_comparison_comp_proj t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.component_union_has_normal_crossings i hi

theorem coefficient_ideal_marked_admissible (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (stageData : ℕ → ResolutionAlgorithm.{u}) (T : ResolutionProblem.{u})
    (h : CoordinateCoverStage.StageHypotheses2 P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    [AlgebraicGeometry.Smooth (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)]
    [AlgebraicGeometry.Surjective (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (hStageData2 : CoordinateCoverStage.IsLocallyOpenImmersion (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid))
    (hMultPos2 : 1 ≤ CoordinateCoverResolutionEquations.problemCoefficientWeight T)
    (d : BlowupSequenceData T.scheme)
    (hpb : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
      (CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid).toBlowupSequenceData.toBlowupSequence d.toBlowupSequence)
    (hNoetherian5 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hStep67 : ∀ i ≤ (CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid).length,
      IsLocallyNoetherian ((CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid).obj i))
    (hcomp : ∀ D : SequencePullbackData (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
        (CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid).toPrincipalization2.toBlowupSequence2 d.toBlowupSequence,
      ∀ (i : ℕ) (hi : i ≤ (CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid).length),
        CoordinateCoverStage.IsLocallyOpenImmersion
          (D.comp i ((CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid).le_principalization_length hi))) :
    d.MarkedAdmissible T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid)
      (CoordinateCoverResolutionEquations.problemCoefficientWeight T) T.boundary := by
  have : AlgebraicGeometry.Flat (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid) := inferInstance
  have D : SequencePullbackData (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
      (CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid).toPrincipalization2.toBlowupSequence2 d.toBlowupSequence :=
    hpb.pullbackDataOfLevels
  exact marked_admissible_of_locally_open T.structureMap2 (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
    (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) T.boundary d
    (CoordinateCoverStage.coverMarkedSequence hinv stageData T h.valid) D hNoetherian5 hStep67 (hcomp D)

end SchemeGeometry
