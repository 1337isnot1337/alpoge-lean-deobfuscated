/- Reading edition
Shows centers of the induced resolution sequence map into the singular locus, since over
smooth schemes all centers are the unit ideal, and restricts embeddings to basic opens for
locality.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.I.InducedAlgorithmBaseChangeCompat
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.I.InducedAlgorithmBasicProperties
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.L.LocalSmoothLiftsAcrossClosedImmersions
import R.AdditionalResults.S.SmoothTransformComponents
import R.AdditionalResults.S.SmoothStrictTransformsAvoidBoundary
import R.AdditionalResults.G.GenericPointsOfEmbeddedStrictTransforms
import R.AdditionalResults.S.SeparationOfComponentsInBlowupCenters
import R.AdditionalResults.V.VanishingIdealCenterAxioms
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveBuilderClosedImmersionPushforward
import R.AdditionalResults.P.PushforwardSequenceComposition
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryStepCompatibilityFromTowerData
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.I.InductiveBuilderPrincipalization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.S.SmoothCenterRadicalProof
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.A.AffineEmbeddingWithZeroCoordinate
import R.AdditionalResults.D.DroppedComponentsTopology
import R.AdditionalResults.A.AffineSpaceSmoothnessAndEmptyBoundary
import R.AdditionalResults.S.StrictTransformGenericPointsAvoidCenters
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.E.EmbeddedSequenceStageMaps
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineResolutionRuleFromPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem smooth_open_iota {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem smooth_restrict_smooth_locus {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem mem_singular_iff_not_smooth {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(nonSmoothLocus f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem ker_restrict_eq_comap {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  IdentityPullback.ker_pullback_open_immersion f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem normalized_eq_trimmed {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : EmbeddedSequenceData k Y hDimY)
    (h : S.totalStepsAreBlowups) : S.inducedSequenceNormalized h = (S.inducedSequence h).trimUnitCenters := rfl

private noncomputable def embeddingDatumBasicOpen {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (D : EmbeddingDatum k Y hDimY)
    (hDataHyp : smoothHasEmptySncBoundary.{u}) (r : Γ(D.ambient2, ⊤)) :
    EmbeddingDatum k (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι ≫ hDimY) where
  ambient2 := (D.ambient2.basicOpen r).toScheme
  ambientStructureMap := (D.ambient2.basicOpen r).ι ≫ D.ambientStructureMap
  emb := D.emb ∣_ D.ambient2.basicOpen r
  fieldInst := (AlgebraicGeometry.isAffineOpen_top D.ambient2).basicOpen r
  evalSmul := by
    have := D.evalSmul
    have := smooth_open_iota (D.ambient2.basicOpen r)
    infer_instance
  evalAdd := inferInstance
  evalMul := by
    have : AlgebraicGeometry.IsAffine (D.ambient2.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.ambient2).basicOpen r
    exact inferInstance
  kerTrivial := inferInstance
  kernel_eq := by
    rw [ker_restrict_eq_comap]
    exact D.kernel_eq.comap_of_open_immersion _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  evalCompat := by
    have := D.evalSmul
    have := smooth_open_iota (D.ambient2.basicOpen r)
    exact hDataHyp k _ _ inferInstance

private theorem induced_alg_smooth_pullback_aux
    (A : PrincipalizationAlgorithm.{u}) (hA : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : EmbeddingDatum k Y p) (D' : EmbeddingDatum k Y' p')
    (φ : D'.ambient2 ⟶ D.ambient2) (hPhiSmooth3 : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.ambientStructureMap = D'.ambientStructureMap)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    isPullbackAfterOmittingEmptyCenters ψ (inducedReducedAlgorithm A hw k Y' p' D')
      (inducedReducedAlgorithm A hw k Y p D) := by
  have := hPhiSmooth3
  exact induced_alg_smooth_pullback A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem centers_in_of_trimmed {X : Scheme.{u}} (s : BlowupSequence2 X) (Z : Set ↥X)
    (h : s.trimUnitCenters.centersSupportedOver Z) : s.centersSupportedOver Z := by
  intro i hi x hx
  have hNonzero : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.obj2 i)) : Set ↥(s.obj2 i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.exists_retained_index_of_ne_top hi hNonzero
  subst hji
  have h1 := h j (by rw [BlowupSequence2.trim_unit_centers_length]; exact hj) x
    (by rw [BlowupSequence2.trim_unit_centers_center]; exact hx)
  rwa [BlowupSequence2.trim_unit_centers_to_base] at h1

private theorem centers_in_congr {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] {S T : EmbeddedSequenceData k Y hDimY} (e : S = T)
    (hS : S.totalStepsAreBlowups) (hT : T.totalStepsAreBlowups) (Z : Set ↥Y)
    (h : (S.inducedSequence hS).centersSupportedOver Z) : (T.inducedSequence hT).centersSupportedOver Z := by
  subst e
  exact h

private theorem quasi_compact_of_embedding_datum {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (D : EmbeddingDatum k Y hDimY) :
    AlgebraicGeometry.QuasiCompact hDimY := by
  rw [← D.comp_eq]
  infer_instance

theorem smooth_strict_centers_top
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY) (t : ℕ)
    (ht : t < (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3) :
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).closureCenterIdeal t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact hDimY := quasi_compact_of_embedding_datum D
  have hiso := IdentityPullback.embedded_component_separation IdentityPullback.vanishing_ideal_is_local hres hB hRadical8
    (IdentityPullback.embedded_generic_point_properties (principalizationAlgorithm hres hRadical8)) k Y hDimY D
  have hle : t ≤ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3 := le_of_lt ht
  have hNoetherianStrict : NoetherianSpace
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme t) :=
    EmbeddedSequenceData.strict_subscheme_noetherian_space _
      (EmbeddedSequenceData.isNoetherian_level (D.toEmbeddedData (principalizationAlgorithm hres hRadical8))) t hle
  have hopen : IsOpen ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).componentsInCenterUnion t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := EmbeddedSequenceData.closureCenter_support_subset
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)) t hy
  have h2 : y ∈ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).componentsInCenterUnion t :=
    IdentityPullback.mem_component_union_of_mem_center hres hB hRadical8 D hSmooth31 t ht y h1
  have h3 := EmbeddedSequenceData.closureCenter_support_subset_keptOpen
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)) t hNoetherianStrict hopen hy
  rw [EmbeddedSequenceData.coe_keptOpen, EmbeddedSequenceData.droppedClosed_eq_union] at h3
  exact h3 h2

theorem smooth_induced_centers_top
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY)
    (hbl : (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).totalStepsAreBlowups) (t : ℕ)
    (ht : t < (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3) :
    ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).inducedSequence hbl).center t = ⊤ := by
  rw [EmbeddedSequenceData.inducedSequence_center, EmbeddedSequenceData.totalCenter_eq,
    smooth_strict_centers_top hres hB hRadical8 D hSmooth31 t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem smooth_trimmed_length_zero
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (D : EmbeddingDatum k Y hDimY)
    (hSmooth31 : AlgebraicGeometry.Smooth hDimY)
    (hbl : (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).totalStepsAreBlowups) :
    ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).inducedSequence hbl).trimmedLength = 0 := by
  by_contra hNonzero
  have h0 : 0 < ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).inducedSequence hbl).trimmedLength :=
    Nat.pos_of_ne_zero hNonzero
  have h1 := BlowupSequence2.retained_index_lt_length _ h0
  have h2 := BlowupSequence2.retained_center_ne_top _ h0
  rw [EmbeddedSequenceData.inducedSequence_length] at h1
  exact h2 (smooth_induced_centers_top hres hB hRadical8 D hSmooth31 hbl _ h1)

private theorem induced_alg_centers_in_singular
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    (hA : PrincipalizationRequirements (principalizationAlgorithm hres hRadical8))
    (hw : inducesBlowups (principalizationAlgorithm hres hRadical8))
    (hDataHyp : smoothHasEmptySncBoundary.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.LocallyOfFinitePresentation hDimY]
    (D : EmbeddingDatum k Y hDimY) :
    (inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).centersSupportedOver
      (↑(nonSmoothLocus hDimY) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus hDimY) : Set ↥Y) := by
    by_contra h
    exact hns ((mem_singular_iff_not_smooth hDimY _).mpr h)
  obtain ⟨W, hWOpen, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus hDimY).isOpen
  have hEmbSpec :
      D.emb
        ((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i x)
        ∈ W := by
    have h2 :
        (inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', hBasicOpen, hxMemBasicOpen, hBasicOpenLe⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.ambient2)
      (show D.emb
          ((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i x)
          ∈ (⟨W, hWOpen⟩ : D.ambient2.Opens) from hEmbSpec)
  obtain ⟨r, hr⟩ := hBasicOpen
  have hyV : (inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i x ∈
      D.emb ⁻¹ᵁ D.ambient2.basicOpen r := by
    have h3 :
        D.emb
          ((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i x)
          ∈ D.ambient2.basicOpen r := by
      rw [hr]; exact hxMemBasicOpen
    exact h3
  have hPreimageSmooth : (D.emb ⁻¹ᵁ D.ambient2.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus hDimY := by
    intro z hz
    have h3 : D.emb z ∈ D.ambient2.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := hBasicOpenLe h3
    rw [hW] at h5
    exact h5
  have hPreimageAffine : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.ambient2).basicOpen r).preimage D.emb
  have hRestrictSmooth : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι ≫ hDimY) :=
    smooth_restrict_smooth_locus hDimY _ hPreimageSmooth
  have hBasicOpenQuasiCompact : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι ≫ hDimY) :=
    inferInstance
  have hlen0 : (inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k
      (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι ≫ hDimY) (embeddingDatumBasicOpen D hDataHyp r)).length = 0 := by
    rw [inducedReducedAlgorithm_apply, normalized_eq_trimmed, BlowupSequence2.trim_unit_centers_length]
    exact smooth_trimmed_length_zero hres hB hRadical8 (embeddingDatumBasicOpen D hDataHyp r) hRestrictSmooth _
  have hps := induced_alg_smooth_pullback_aux (principalizationAlgorithm hres hRadical8) hA hw k Y
      (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).toScheme hDimY
      ((D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι ≫ hDimY) D (embeddingDatumBasicOpen D hDataHyp r)
      (D.ambient2.basicOpen r).ι (smooth_open_iota (D.ambient2.basicOpen r))
      (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.ambient2.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, hPsSix, h7⟩ := hps
  have hStructMapMem :
      (inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', hxPreimage⟩ := hStructMapMem
  obtain ⟨z, hzFst, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι)
      (g := (inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i)
      x' x hxPreimage
  have hex : ∃ w, w ∈
      (((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι
          ((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι
            ((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2
              i))).support) : Set _) := by
      rw [SchemeGeometry.support_comap_eq_preimage2]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.ambient2.basicOpen r).ι
          ((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).structureMap2 i)) z
          ∈ (↑((inducedReducedAlgorithm (principalizationAlgorithm hres hRadical8) hw k Y hDimY D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem induced_centers_in_singular
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    (hA : PrincipalizationRequirements (principalizationAlgorithm hres hRadical8))
    (hw : inducesBlowups (principalizationAlgorithm hres hRadical8))
    (hDataHyp : smoothHasEmptySncBoundary.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.LocallyOfFinitePresentation hDimY]
    (D : EmbeddingDatum k Y hDimY)
    (hbl : (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).totalStepsAreBlowups) :
    ((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).inducedSequence hbl).centersSupportedOver
      (↑(nonSmoothLocus hDimY) : Set ↥Y) := by
  apply centers_in_of_trimmed
  have h := induced_alg_centers_in_singular hres hB hRadical8 hA hw hDataHyp D
  rw [inducedReducedAlgorithm_apply] at h
  exact h

theorem chosen_alg_induced_singular_compat :
    AlgInducedSingularCompatible.{u} chosenPrincipalization affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth chosen_affine_total_steps_blowups := by
  intro k _ _ Y hDimY _ _ _ _
  unfold SchemeGeometry.AffineSpaceEmbedding.InducedSingularCompatible
  have hConstructionSpec :
      ((affineEmbeddingDatum affine_embedding_avoiding_components affine_space_empty_boundary_snc affine_space_projection_smooth
          k Y hDimY).toEmbeddedData chosenPrincipalization).totalStepsAreBlowups :=
    chosen_principalization_blowups k Y hDimY _
  have key := induced_centers_in_singular blowup_restriction_property
    resolution_components_valid smooth_center_radical_holds
    (principalization_requirements blowup_restriction_property resolution_components_valid
      smooth_center_radical_holds
      (pushforward_of_valid_builder (resolutionComponents blowup_restriction_property) resolution_components_valid))
    chosen_principalization_blowups smooth_has_empty_snc_boundary
    (affineEmbeddingDatum affine_embedding_avoiding_components affine_space_empty_boundary_snc affine_space_projection_smooth
      k Y hDimY) hConstructionSpec
  rw [← AffineSpaceEmbedding.toEmbeddedData_inducedSequence]
  exact centers_in_congr
    (affineEmbeddingDatum_toEmbeddedData chosenPrincipalization affine_embedding_avoiding_components
      affine_space_empty_boundary_snc affine_space_projection_smooth k Y hDimY) hConstructionSpec _ _ key

end SchemeGeometry
