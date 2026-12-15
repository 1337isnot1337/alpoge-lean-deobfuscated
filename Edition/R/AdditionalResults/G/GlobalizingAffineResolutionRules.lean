/- Reading edition
Shows the affine resolution rule is compatible with smooth morphisms of fixed relative
dimension, using Zariski locality and étale squares, and combines descent compatibilities
to obtain a global resolution rule.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.O.OpenCoproductRefinementMaps
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.A.AffineRuleCompatibilityProperties
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequencesPart2
import R.AdditionalResults.E.EtaleLocalSequenceUniqueness
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.A.AffineBlowupRuleDescentCompatibility
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.T.TrimmingReindexedBlowupPullbacks
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.S.SmoothRelativeDimensionRestriction
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.L.LocalCoversOfBlowupSequences
import R.AdditionalResults.L.LocalCoverControlsCenterImages
import R.AdditionalResults.D.DenseSmoothLocusPreimage
import R.AdditionalResults.P.PropernessFromLocalSequences
import R.AdditionalResults.G.GluingResolutionNormalCrossings
import R.AdditionalResults.S.SmoothnessFromAffineSequenceCovers
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.S.SmoothLocusIsomorphismByDescent
import R.AdditionalResults.R.ResolutionSequenceValidity
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def isSmoothRelDimCompatible (B : AffineBlowupSequenceRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) (hDimV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.LocallyOfFiniteType hDimV] [AlgebraicGeometry.QuasiCompact hDimV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u],
    u ≫ hDimY = hDimV → isPullbackAfterOmittingEmptyCenters u (B k V hDimV) (B k Y hDimY)

theorem affine_rule_smooth_compat (A : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31)
    (hcmp : StableAffineEmbeddingEquivalence.{u}) :
    isSmoothRelDimCompatible (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex) := by
  intro k _ _ Y V hDimY hDimV _ _ _ _ _ _ _ _ u r _ hu
  exact affine_rule_smooth_pullback A hAlg hw hClosedEmbed hBoundary5 hSmooth31 hex hcmp
    k Y V hDimY hDimV u r hu

private theorem smooth_rel_dim_comp_etale_right {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r f]
    [AlgebraicGeometry.SmoothOfRelativeDimension 0 g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (r + 0) (f ≫ g) := inferInstance
  simpa using h

private theorem smooth_rel_dim_comp_etale_left {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension 0 f]
    [AlgebraicGeometry.SmoothOfRelativeDimension r g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (0 + r) (f ≫ g) := inferInstance
  simpa using h

private theorem image_open_le_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : X.Opens) (U₀ : Y.Opens)
    (W : Z.toScheme.Opens) (e : W ≤ (Z.ι ≫ f) ⁻¹ᵁ U₀) : Z.ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := by
  rintro x ⟨w, hw, rfl⟩
  simpa using e hw

private theorem smooth_rel_dim_respects_iso (r : ℕ) :
    MorphismProperty.RespectsIso
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have hL : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact smooth_rel_dim_comp_etale_left i f r
  have hR : MorphismProperty.RespectsRight
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact smooth_rel_dim_comp_etale_right f i r
  exact ⟨⟩

private theorem smooth_rel_dim_of_open_cover (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (H : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension r ((U i).ι ≫ f)) :
    AlgebraicGeometry.SmoothOfRelativeDimension r f := by
  refine ⟨fun x => ?_⟩
  have htop : x ∈ (⊤ : X.Opens) := trivial
  rw [← hU] at htop
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  obtain ⟨H'⟩ := H i
  obtain ⟨U₀, hU₀, W, hW, hxW, e, hSmooth31⟩ := H' ⟨x, hi⟩
  have e' : (U i).ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := image_open_le_preimage f (U i) U₀ W e
  have hle : W ≤ (U i).ι ⁻¹ᵁ ((U i).ι ''ᵁ W) := by
    intro w hw
    exact ⟨w, hw, rfl⟩
  refine ⟨U₀, hU₀, (U i).ι ''ᵁ W, hW.image_of_isOpenImmersion (U i).ι,
    ⟨⟨x, hi⟩, hxW, rfl⟩, e', ?_⟩
  have h1 := Scheme.Hom.appLE_comp_appLE (U i).ι f U₀ ((U i).ι ''ᵁ W) W e' hle
  have h2 := Scheme.Opens.ι_appLE (U i) ((U i).ι ''ᵁ W) W hle
  have h3 : X.presheaf.map (homOfLE (le_refl ((U i).ι ''ᵁ W))).op
      = 𝟙 (X.presheaf.obj (Opposite.op ((U i).ι ''ᵁ W))) := by
    simp
  have h23 := h2.trans h3
  have key : ((U i).ι ≫ f).appLE U₀ W e = f.appLE U₀ ((U i).ι ''ᵁ W) e' :=
    h1.symm.trans ((congrArg (fun m => f.appLE U₀ ((U i).ι ''ᵁ W) e' ≫ m) h23).trans
      (Category.comp_id _))
  exact Eq.mp (congrArg (fun m =>
    RingHom.IsStandardSmoothOfRelativeDimension r (CommRingCat.Hom.hom m)) key) hSmooth31

private theorem smooth_rel_dim_zariski_local_source (r : ℕ) :
    AlgebraicGeometry.IsZariskiLocalAtSource
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have := smooth_rel_dim_respects_iso r
  refine AlgebraicGeometry.IsZariskiLocalAtSource.mk' ?_ ?_
  · intro X Y f U hf
    have := hf
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 U.ι := inferInstance
    exact smooth_rel_dim_comp_etale_left U.ι f r
  · intro X Y f ι U hU H
    exact smooth_rel_dim_of_open_cover r f U hU H

theorem smooth_rel_dim_open_coproduct_hom {X' X : Scheme.{u}} (φ : X' ⟶ X) (r : ℕ)
    [AlgebraicGeometry.SmoothOfRelativeDimension r φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    AlgebraicGeometry.SmoothOfRelativeDimension r (openCoproductHom φ U V β hβ) := by
  have := smooth_rel_dim_zariski_local_source r
  have h : ∀ a : κ, AlgebraicGeometry.SmoothOfRelativeDimension r
      (φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a)) := by
    intro a
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0
        (Sigma.ι (fun i => (U i).toScheme) (β a)) := inferInstance
    exact smooth_rel_dim_comp_etale_right _ _ r
  exact AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc h

theorem exists_etale_affine_smooth_square {k : Type u} [Field k]
    {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ]
    (hφ : φ ≫ f = f') :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
      (W' : Scheme.{u}) (q' : W' ⟶ Spec (CommRingCat.of k)) (c' : W' ⟶ X') (ψ : W' ⟶ W),
      AlgebraicGeometry.IsAffine W ∧ AlgebraicGeometry.IsReduced W ∧
        AlgebraicGeometry.LocallyOfFiniteType q ∧ AlgebraicGeometry.QuasiCompact q ∧
        AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ f = q ∧
      AlgebraicGeometry.IsAffine W' ∧ AlgebraicGeometry.IsReduced W' ∧
        AlgebraicGeometry.LocallyOfFiniteType q' ∧ AlgebraicGeometry.QuasiCompact q' ∧
        AlgebraicGeometry.Etale c' ∧ AlgebraicGeometry.Surjective c' ∧ c' ≫ f' = q' ∧
      AlgebraicGeometry.SmoothOfRelativeDimension r ψ ∧ ψ ≫ c = c' ≫ φ ∧ ψ ≫ q = q' := by
  have hCompactX : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have hCompactXPrime : CompactSpace ↥X' := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨ι, hι, U, hUAffine, hCoverTop⟩ := exists_finite_affine_open_cover X
  have : Finite ι := hι
  obtain ⟨κ, hκ, V, β, hVAffine, hβ, hVCover⟩ := exists_finite_affine_refinement φ U hCoverTop
  have : Finite κ := hκ
  have hAffineCover : AlgebraicGeometry.IsAffine (openCoproduct X U) := is_affine_open_coproduct X U hUAffine
  have hAffineBasic : AlgebraicGeometry.IsAffine (openCoproduct X' V) := is_affine_open_coproduct X' V hVAffine
  have hCompactCoprod : CompactSpace ↥(openCoproduct X U) := inferInstance
  have hCompactCoprodV : CompactSpace ↥(openCoproduct X' V) := inferInstance
  exact ⟨openCoproduct X U, openCoproductMap X U ≫ f, openCoproductMap X U,
    openCoproduct X' V, openCoproductMap X' V ≫ f', openCoproductMap X' V,
    openCoproductHom φ U V β hβ,
    hAffineCover, inferInstance, inferInstance,
    quasi_compact_of_compact_subsingleton (openCoproductMap X U ≫ f), inferInstance,
    surjective_open_coproduct_map X U hCoverTop, rfl,
    hAffineBasic, inferInstance, inferInstance,
    quasi_compact_of_compact_subsingleton (openCoproductMap X' V ≫ f'), inferInstance,
    surjective_open_coproduct_map X' V hVCover, rfl,
    smooth_rel_dim_open_coproduct_hom φ r U V β hβ,
    open_coproduct_hom_comp_map φ U V β hβ,
    (by rw [← Category.assoc, open_coproduct_hom_comp_map, Category.assoc, hφ])⟩

theorem global_compat_of_etale_descent (B : AffineBlowupSequenceRule.{u})
    (hB : isSmoothRelDimCompatible B) (R : ResolutionRule.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], IsEtaleDescentOfAffineRule B k Y p (R k Y p)) :
    isSmoothFunctorial R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  obtain ⟨W, q, c, W', q', c', ψ, hAffineCover, hWSpec10, hgSmooth, hgFlatPrime, hChartSpec, hChartAux, hChartMap,
    hAffineBasic, hFiniteW, hCover15, hCoverW, hFiniteType2, hcSurj, hcSmooth, hCompat21, hPsiDiff, hPsiLift2⟩ :=
    exists_etale_affine_smooth_square f f' φ r hφ
  have := hAffineCover
  have := hWSpec10
  have := hgSmooth
  have := hgFlatPrime
  have := hChartSpec
  have := hChartAux
  have := hAffineBasic
  have := hFiniteW
  have := hCover15
  have := hCoverW
  have := hFiniteType2
  have := hcSurj
  have := hCompat21
  have hPhiSmooth3 : AlgebraicGeometry.Smooth φ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r φ
  have hPsiSmooth3 : AlgebraicGeometry.Smooth ψ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r ψ
  have hPhiFlat : AlgebraicGeometry.Flat φ := inferInstance
  have hPsiFlat : AlgebraicGeometry.Flat ψ := inferInstance
  have hcFlat : AlgebraicGeometry.Flat c' := inferInstance
  have hcs : ∀ y : ↥X, ∃ w, c w = y := fun y => hChartAux.surj y
  have hSurj : ∀ y : ↥X', ∃ w, c' w = y := fun y => hcSurj.surj y
  have hA : IsSequencePullback c (B k W q) (R k X f) := hR k X f W q c hChartMap hcs
  have hA' : IsSequencePullback c' (B k W' q') (R k X' f') := hR k X' f' W' q' c' hcSmooth hSurj
  have hC : isPullbackAfterOmittingEmptyCenters ψ (B k W' q') (B k W q) := hB k W W' q q' ψ r hPsiLift2
  have h1 : IsSequencePullback φ ((R k X f).flatPullback φ) (R k X f) :=
    is_sequence_pullback_flat_pullback (R k X f) φ
  have h2 : IsSequencePullback c' (((R k X f).flatPullback φ).flatPullback c')
      ((R k X f).flatPullback φ) :=
    is_sequence_pullback_flat_pullback ((R k X f).flatPullback φ) c'
  have h3 : IsSequencePullback (c' ≫ φ) (((R k X f).flatPullback φ).flatPullback c')
      (R k X f) := h2.comp h1
  have h4 : IsSequencePullback ψ ((B k W q).flatPullback ψ) (B k W q) :=
    is_sequence_pullback_flat_pullback (B k W q) ψ
  have h5 : IsSequencePullback (c' ≫ φ) ((B k W q).flatPullback ψ) (R k X f) := by
    have hPullbackComp : IsSequencePullback (ψ ≫ c) ((B k W q).flatPullback ψ) (R k X f) := h4.comp hA
    rwa [hPsiDiff] at hPullbackComp
  have hTrim := h3.unique_up_to_iso h5
  have h7 := hTrim.trimUnitCenters
  have hTrimPull : isPullbackAfterOmittingEmptyCenters ψ ((B k W q).flatPullback ψ).trimUnitCenters (B k W q) := h4.trim_unit_centers
  have hComposite := hC.unique_up_to_iso2 hTrimPull
  have hTrans := hComposite.trans h7.symm
  have hTrimH2 := h2.trimUnitCenters
  have h12 := hA'.descend5 hTrimH2 hTrans
  have h13 : isPullbackAfterOmittingEmptyCenters φ ((R k X f).flatPullback φ).trimUnitCenters (R k X f) :=
    h1.trim_unit_centers
  exact h13.of_sequence_iso h12.symm

private theorem resolution_of_etale_descent (B : AffineBlowupSequenceRule.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      IsResolutionSequence k Y p (B k Y p))
    (hCoverCompat : AffineEtaleCoverCompatibility B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (s : BlowupSequence2 Y) (hc : IsEtaleDescentOfAffineRule B k Y p s) :
    IsResolutionSequence k Y p s := by
  obtain ⟨W, q, g, hAffineCover, hWSpec10, hgSmooth, hgFlatPrime, hChartProp, hgsurj, hgq⟩ :=
    exists_reduced_affine_etale_cover Y p
  have := hAffineCover
  have := hWSpec10
  have := hgSmooth
  have := hgFlatPrime
  have := hChartProp
  have := hgsurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hsurj : ∀ y : ↥Y, ∃ w, g w = y := fun y => hgsurj.surj y
  have h1 : IsSequencePullback g (B k W q) s := hc W q g hgq hsurj
  have h2 : IsSequencePullback g (B k W q) (B k Y p) := hCoverCompat k Y W p q g hgq hsurj
  exact IsResolutionSequence.of_sequence_iso k Y p (h2.descend5 h1 (BlowupSequence2.sequenceIso_refl _)) (hres k Y p)

private theorem global_rule_is_resolution (B : AffineBlowupSequenceRule.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      IsResolutionSequence k Y p (B k Y p))
    (hCoverCompat : AffineEtaleCoverCompatibility B) (R : ResolutionRule.{u})
    (hRSpec6 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], IsEtaleDescentOfAffineRule B k Y p (R k Y p))
    (hSmooth32 : isSmoothFunctorial R)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X] :
    IsResolutionSequence k X f (R k X f) := by
  have hCoverOpen : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsOpenImmersion (X.affineCover.f i) := fun _ => inferInstance
  have hA : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsAffine (X.affineCover.X i) := fun _ => inferInstance
  have hReducedCover : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    intro i
    have := hCoverOpen i
    exact inferInstance
  have hCoverFiniteType : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.LocallyOfFiniteType (X.affineCover.f i ≫ f) := by
    intro i
    have := hCoverOpen i
    exact inferInstance
  have hQcCover : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.QuasiCompact (X.affineCover.f i ≫ f) := by
    intro i
    have := hA i
    have : CompactSpace ↥(X.affineCover.X i) := inferInstance
    exact quasi_compact_of_compact_subsingleton (X.affineCover.f i ≫ f)
  have hEtaleCover : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.SmoothOfRelativeDimension 0 (X.affineCover.f i) := by
    intro i
    have := hCoverOpen i
    exact inferInstance
  have d : LocalSequenceCover k f (R k X f) := by
    refine
      { cover := X.affineCover
        seq := fun i =>
          haveI := hCoverFiniteType i
          haveI := hQcCover i
          haveI := hReducedCover i
          R k (X.affineCover.X i) (X.affineCover.f i ≫ f)
        isPullback := ?_
        finiteType := hCoverFiniteType
        hCoverSpec2 := ?_ }
    · intro i
      have := hCoverFiniteType i
      have := hQcCover i
      have := hReducedCover i
      have := hEtaleCover i
      exact hSmooth32 k X (X.affineCover.X i) f (X.affineCover.f i ≫ f)
        (X.affineCover.f i) 0 rfl
    · intro i
      have := hA i
      have := hCoverFiniteType i
      have := hQcCover i
      have := hReducedCover i
      exact resolution_of_etale_descent B hres hCoverCompat k (X.affineCover.X i)
        (X.affineCover.f i ≫ f)
        (R k (X.affineCover.X i) (X.affineCover.f i ≫ f))
        (hRSpec6 k (X.affineCover.X i) (X.affineCover.f i ≫ f))
  refine ⟨d.smooth_global_top_over_field, d.isProper_of_local_sequences, d.isIso_restrict_smooth_locus, ?_,
    d.centers_map_into_closed_locus, d.normal_crossings_nonsmooth_preimage⟩
  exact d.dense_preimage_smooth_locus

theorem global_resolution_exists_of_affine (B : AffineBlowupSequenceRule.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      IsResolutionSequence k Y p (B k Y p))
    (hCoverCompat : AffineEtaleCoverCompatibility B) (hopen : AffineOpenImmersionCompatibility B)
    (hField : IsFieldExtensionCompatible B) (hsmooth : isSmoothRelDimCompatible B) :
    existsFunctorialResolution.{u} := by
  have hGeneral : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (B k Y p).length → (B k Y p).center i ≠ ⊤ := by
    intro k _ _ Y p _ _ _ _ i hi
    exact AffineBlowupSequenceRule.center_ne_top_of_open_compat B hopen k Y p i hi
  have H := descent_existence_of_nonunit_centers B hGeneral hCoverCompat
  obtain ⟨R, hRSpec6⟩ : ∃ R : ResolutionRule.{u},
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
        (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
        [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        IsEtaleDescentOfAffineRule B k Y p (R k Y p) :=
    ⟨fun k _ _ Y p _ _ _ => (H k Y p).choose,
      fun k _ _ Y p _ _ _ => (H k Y p).choose_spec.2⟩
  have hSmooth32 : isSmoothFunctorial R :=
    global_compat_of_etale_descent B hsmooth R hRSpec6
  refine ⟨R, ?_, hSmooth32, descended_rule_compatibility B hopen hField R hRSpec6⟩
  refine (valid_iff_forall_is_resolution_sequence R).mpr ?_
  intro k _ _ X f _ _ _
  exact global_rule_is_resolution B hres hCoverCompat R hRSpec6 hSmooth32 k X f

theorem global_resolution_exists_from_algorithm (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31) (hcmp : StableAffineEmbeddingEquivalence.{u})
    (hResolution3 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      IsResolutionSequence k Y p (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex k Y p)) :
    existsFunctorialResolution.{u} :=
  global_resolution_exists_of_affine
    (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex) hResolution3
    (affine_rule_etale_compat A hAlg hw hClosedEmbed hBoundary5 hSmooth31 hex hcmp)
    (affine_rule_open_compat A hAlg hw hClosedEmbed hBoundary5 hSmooth31 hex hcmp)
    (affine_rule_field_ext_compat A hAlg hw hClosedEmbed hBoundary5 hSmooth31 hex hcmp)
    (affine_rule_smooth_compat A hAlg hw hClosedEmbed hBoundary5 hSmooth31 hex hcmp)

end SchemeGeometry

end
