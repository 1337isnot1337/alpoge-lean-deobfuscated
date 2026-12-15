/- Reading edition
Establishes flatness and local finite type for coproduct morphisms and constructs common
refinements of affine embeddings with smooth ambient maps and pullback squares.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.A.AffineSpaceCoordinateExtensions
import R.AdditionalResults.S.SmoothLocalEquationsCriterion
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.S.SmoothLocalEquationsUnderZeroExtension
import R.AdditionalResults.E.EventualAffineEmbeddingEquations
import R.AdditionalResults.A.AffineReindexingAndOneCoordinateExtension
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.C.ComponentAvoidanceUnderFlatPullback
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.B.BasicOpenReciprocalEmbedding
import R.AdditionalResults.S.SmoothPullbackChartPresentations
import R.AdditionalResults.L.LocalSmoothEmbeddingPullbackCharts
import R.AdditionalResults.A.AffineCoproductEmbeddingsByTranslation
import R.AdditionalResults.F.FiniteSchemeCoproductPullbacks
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem locallyOfFiniteType_localAtSource :
    IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) := by
  have hProp15 : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ hProp15

private theorem flat_localAtSource :
    IsZariskiLocalAtSource (@Flat.{u}) := by
  have hProp15 : HasRingHomProperty (@Flat.{u}) RingHom.Flat := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Flat.{u}) _ hProp15

private theorem locallyOfFiniteType_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (Limits.Sigma.desc f) := by
  have := locallyOfFiniteType_localAtSource
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem flat_sigma_desc {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Flat (f i)) : Flat (Limits.Sigma.desc f) := by
  have := flat_localAtSource
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem common_affine_embedding_refinement_aux (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (k : Type u) [Field k] [CharZero k]
    (hNormalCrossings2 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → IsSimpleNormalCrossings q [])
    (Y V : Scheme.{u}) (hDimY : Y ⟶ Spec (CommRingCat.of k))
    (hDimV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.LocallyOfFiniteType hDimV] [AlgebraicGeometry.QuasiCompact hDimV]
    (G : EmbeddingDatum k Y hDimY) (P : HomogeneousAffineEmbedding G)
    (H : EmbeddingDatum k V hDimV) (Q : HomogeneousAffineEmbedding H)
    (u : V ⟶ Y) (r : ℕ) (hu : u ≫ hDimY = hDimV)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (pt : ι → ↥V)
    (ch : ∀ i, SmoothPullbackPresentation P H u r (pt i))
    (N : ℕ) (hN : ∀ i, (ch i).threshold ≤ N)
    (hcov : (⨆ i, (ch i).domainOpen) = ⊤) :
    ∃ (V'' : Scheme.{u}) (hValidShrink : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType hValidShrink ∧ AlgebraicGeometry.QuasiCompact hValidShrink ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ hDimV = hValidShrink ∧
      (∃ (G' : EmbeddingDatum k V'' hValidShrink) (f : G'.ambient2 ⟶ G.ambient2),
        Nonempty (HomogeneousAffineEmbedding G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.ambientStructureMap = G'.ambientStructureMap ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : EmbeddingDatum k V'' hValidShrink) (g : H'.ambient2 ⟶ H.ambient2),
        Nonempty (HomogeneousAffineEmbedding H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.ambientStructureMap = H'.ambientStructureMap ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have hSpecSubsingleton : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hDomainAffine : ∀ i, IsAffine (((ch i).domainOpen).toScheme) := fun i =>
    (ch i).domain_is_affine_open
  have hAmbientAffine : ∀ i, IsAffine ((ch i).ambient2) := fun i => (ch i).fieldInst
  have hBasicOpenAffine : ∀ i, IsAffine ((H.ambient2.basicOpen ((ch i).func)).toScheme) := fun i =>
    (isAffineOpen_top H.ambient2).basicOpen ((ch i).func)
  have hCoprodAffine : IsAffine (openCoproduct V fun i => (ch i).domainOpen) :=
    is_affine_open_coproduct V _ fun i => (ch i).domain_is_affine_open
  have hVCompact : CompactSpace ↥(openCoproduct V fun i => (ch i).domainOpen) := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ι → k, Function.Injective e := by
    refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : k), fun a b hab => ?_⟩
    have h2 : (Fintype.equivFin ι a : ℕ) = (Fintype.equivFin ι b : ℕ) := Nat.cast_injective hab
    exact (Fintype.equivFin ι).injective (Fin.eq_of_val_eq h2)
  refine ⟨openCoproduct V (fun i => (ch i).domainOpen),
    (openCoproductMap V fun i => (ch i).domainOpen) ≫ hDimV,
    openCoproductMap V (fun i => (ch i).domainOpen),
    hCoprodAffine, inferInstance, inferInstance,
    quasi_compact_of_compact_subsingleton .., inferInstance,
    surjective_open_coproduct_map V _ hcov, rfl, ?_, ?_⟩
  · have hSigmaPullback : IsPullback (Limits.Sigma.map fun i => (ch i).ambientEmb)
        ((openCoproductMap V fun i => (ch i).domainOpen) ≫ u)
        (Limits.Sigma.desc fun i => (ch i).basicMap) G.emb := by
      have h0 : IsPullback (Limits.Sigma.map fun i => (ch i).ambientEmb)
          (Limits.Sigma.desc fun i => ((ch i).domainOpen).ι ≫ u)
          (Limits.Sigma.desc fun i => (ch i).basicMap) G.emb :=
        is_pullback_sigma_map_desc G.emb (fun i => (ch i).ambient2)
          (fun i => ((ch i).domainOpen).toScheme) (fun i => (ch i).ambientEmb)
          (fun i => ((ch i).domainOpen).ι ≫ u) (fun i => (ch i).basicMap)
          (fun i => (ch i).isPullback)
      have hSigmaDescComp : (Limits.Sigma.desc fun i => ((ch i).domainOpen).ι ≫ u)
          = (openCoproductMap V fun i => (ch i).domainOpen) ≫ u := by
        refine Limits.Sigma.hom_ext _ _ fun i => ?_
        simp
      rwa [hSigmaDescComp] at h0
    have hBasicDescSmooth : Smooth (Limits.Sigma.desc fun i => (ch i).basicMap) :=
      smooth_sigma_desc _ fun i => (ch i).hBasicSmooth
    have hBasicDescComp : (Limits.Sigma.desc fun i => (ch i).basicMap) ≫ G.ambientStructureMap
        = Limits.Sigma.desc fun i => (ch i).ambientStructureMap := by
      refine Limits.Sigma.hom_ext _ _ fun i => ?_
      simp [(ch i).comp_eq]
    have hBasicCompSmooth :
        Smooth ((Limits.Sigma.desc fun i => (ch i).basicMap) ≫ G.ambientStructureMap) := by
      rw [hBasicDescComp]
      exact smooth_sigma_desc _ fun i => (ch i).evalSmul
    have hBasicCompFiniteType :
        LocallyOfFiniteType ((Limits.Sigma.desc fun i => (ch i).basicMap) ≫ G.ambientStructureMap) := by
      rw [hBasicDescComp]
      exact locallyOfFiniteType_sigma_desc _ fun i => (ch i).evalAdd
    have hSigmaAffine : IsAffine (∐ fun i => (ch i).ambient2) := inferInstance
    have hSigmaCompact : CompactSpace ↥(∐ fun i => (ch i).ambient2) := inferInstance
    have hBasicCompQuasiCompact :
        QuasiCompact ((Limits.Sigma.desc fun i => (ch i).basicMap) ≫ G.ambientStructureMap) :=
      quasi_compact_of_compact_subsingleton ..
    have hSigmaClosedImmersion : IsClosedImmersion (Limits.Sigma.map fun i => (ch i).ambientEmb) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        hSigmaPullback.flip G.kerTrivial
    have hEmbQuasiCompact : QuasiCompact G.emb := inferInstance
    have hSigmaQuasiCompact : QuasiCompact (Limits.Sigma.map fun i => (ch i).ambientEmb) :=
      quasi_compact_of_pullback hSigmaPullback.flip
    have hBasicDescFlat : Flat (Limits.Sigma.desc fun i => (ch i).basicMap) :=
      flat_sigma_desc _ fun i => inferInstance
    have hSigmaKerEq : (Limits.Sigma.map fun i => (ch i).ambientEmb).ker
        = G.emb.ker.comap (Limits.Sigma.desc fun i => (ch i).basicMap) :=
      ker_eq_comap_of_flat_pullback hSigmaPullback.flip
    have hSigmaKerSpec : SupportContainsNoComponent (Limits.Sigma.map fun i => (ch i).ambientEmb).ker := by
      rw [hSigmaKerEq]
      exact SupportContainsNoComponent.comap_of_flat2 G.kernel_eq _
    have hSigmaMapComp : (Limits.Sigma.map fun i => (ch i).ambientEmb) ≫
        ((Limits.Sigma.desc fun i => (ch i).basicMap) ≫ G.ambientStructureMap)
        = (openCoproductMap V fun i => (ch i).domainOpen) ≫ hDimV := by
      rw [← Category.assoc, hSigmaPullback.w, Category.assoc, G.comp_eq, Category.assoc, hu]
    refine ⟨ofClosedImmersion (∐ fun i => (ch i).ambient2)
        ((Limits.Sigma.desc fun i => (ch i).basicMap) ≫ G.ambientStructureMap)
        (Limits.Sigma.map fun i => (ch i).ambientEmb) hSigmaKerSpec hSigmaMapComp (hNormalCrossings2 _ _ hBasicCompSmooth),
      Limits.Sigma.desc fun i => (ch i).basicMap, ⟨?_⟩, hBasicDescSmooth, rfl, hSigmaPullback⟩
    have hpres : ∀ i, ∃ σ : (ch i).ambient2 ⟶ affineSpaceOverField k (ULift.{u, 0} (Fin (P.dim + N + 1))),
        IsClosedImmersion σ ∧
        σ ≫ affineSpaceProjection k (ULift.{u, 0} (Fin (P.dim + N + 1))) = (ch i).ambientStructureMap ∧
        HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
          (P.degree7 + (N - r) + 1) := fun i => (ch i).presentation N (hN i)
    choose σ hClosedImmersions hSigmaComp hSigmaSpec13 using hpres
    have hSigmaClosed : ∀ i, IsClosedImmersion (σ i) := hClosedImmersions
    have hTaggedClosedImmersion :
        IsClosedImmersion (coproductSliceMap k (P.dim + N + 1) e (fun i => (ch i).ambient2) σ) :=
      isClosedImmersion_coproductSliceMap k (P.dim + N + 1) e he (fun i => (ch i).ambient2) σ
    have hCombinedClosedImmersion :
        IsClosedImmersion (reindexedCoproductSliceMap k (P.dim + N + 1) e (fun i => (ch i).ambient2) σ) :=
      inferInstance
    refine ⟨P.degree7 + (N - r) + 1 + 1, P.dim + N + 1 + 1,
      reindexedCoproductSliceMap k (P.dim + N + 1) e (fun i => (ch i).ambient2) σ, by omega, by omega,
      hCombinedClosedImmersion, ?_, ?_⟩
    · refine reindexedCoproductSliceMap_projection k (P.dim + N + 1) e (fun i => (ch i).ambient2) σ _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (ch j).ambient2) i ≫
          ((Limits.Sigma.desc fun j => (ch j).basicMap) ≫ G.ambientStructureMap) =
          σ i ≫ affineSpaceProjection k (ULift.{u, 0} (Fin (P.dim + N + 1)))
      simp [(ch i).comp_eq, hSigmaComp i]
    · exact smooth_coordinates_reindexed_slices hSmooth31 k (P.dim + N + 1)
        (P.degree7 + (N - r) + 1) e he (fun i => (ch i).ambient2) σ hSigmaSpec13
  · have hRestrictPullback : IsPullback
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient2.basicOpen ((ch i).func)))
        (openCoproductMap V fun i => (ch i).domainOpen)
        (openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) H.emb :=
      is_pullback_sigma_map_desc H.emb
        (fun i => (H.ambient2.basicOpen ((ch i).func)).toScheme)
        (fun i => ((ch i).domainOpen).toScheme)
        (fun i => H.emb ∣_ H.ambient2.basicOpen ((ch i).func))
        (fun i => ((ch i).domainOpen).ι)
        (fun i => (H.ambient2.basicOpen ((ch i).func)).ι)
        (fun i => (ch i).restricted_embedding_is_pullback)
    have hCoprodSmooth : Smooth (openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) :=
      smooth_sigma_desc _ fun i => inferInstance
    have hCoverFiniteType2 : LocallyOfFiniteType
        (openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) :=
      inferInstance
    have hCoverFlat : Flat (openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) :=
      flat_sigma_desc _ fun i => inferInstance
    have hCoverAffine : IsAffine (openCoproduct H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) :=
      is_affine_open_coproduct H.ambient2 _ fun i =>
        (isAffineOpen_top H.ambient2).basicOpen ((ch i).func)
    have hCoverCompact :
        CompactSpace ↥(openCoproduct H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) :=
      inferInstance
    have hCompSmooth : Smooth
        ((openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) ≫
          H.ambientStructureMap) := inferInstance
    have hCoverCompFiniteType : LocallyOfFiniteType
        ((openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) ≫
          H.ambientStructureMap) := inferInstance
    have hCompQuasiCompact : QuasiCompact
        ((openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) ≫
          H.ambientStructureMap) := quasi_compact_of_compact_subsingleton ..
    have hRestrictClosedImmersion : IsClosedImmersion
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient2.basicOpen ((ch i).func))) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        hRestrictPullback.flip H.kerTrivial
    have hHEmbQuasiCompact : QuasiCompact H.emb := inferInstance
    have hRestrictQuasiCompact : QuasiCompact
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient2.basicOpen ((ch i).func))) :=
      quasi_compact_of_pullback hRestrictPullback.flip
    have hKerEq :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient2.basicOpen ((ch i).func))).ker
          = H.emb.ker.comap
            (openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) :=
      ker_eq_comap_of_flat_pullback hRestrictPullback.flip
    have hKerProp : SupportContainsNoComponent
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient2.basicOpen ((ch i).func))).ker := by
      rw [hKerEq]
      exact SupportContainsNoComponent.comap_of_flat2 H.kernel_eq _
    have hSigmaComp2 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient2.basicOpen ((ch i).func))) ≫
          ((openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) ≫
            H.ambientStructureMap)
          = (openCoproductMap V fun i => (ch i).domainOpen) ≫ hDimV := by
      rw [← Category.assoc, hRestrictPullback.w, Category.assoc, H.comp_eq]
    refine ⟨ofClosedImmersion
        (openCoproduct H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func))
        ((openCoproductMap H.ambient2 fun i => H.ambient2.basicOpen ((ch i).func)) ≫ H.ambientStructureMap)
        (Limits.Sigma.map fun i => (H.emb ∣_ H.ambient2.basicOpen ((ch i).func)))
        hKerProp hSigmaComp2 (hNormalCrossings2 _ _ hCompSmooth),
      openCoproductMap H.ambient2 (fun i => H.ambient2.basicOpen ((ch i).func)), ⟨?_⟩, hCoprodSmooth, rfl,
      hRestrictPullback⟩
    have hChartClosedImmersion : ∀ i, IsClosedImmersion
        (basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) :=
      fun i => inferInstance
    have hChartComp : ∀ i,
        (basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            affineSpaceProjection k (ULift.{u, 0} (Fin (Q.dim + 1)))
          = (H.ambient2.basicOpen ((ch i).func)).ι ≫ H.ambientStructureMap := by
      intro i
      rw [Category.assoc, reindex_iso_hom_comp_field_projection]
      exact reciprocal_embedding_over_base k Q.dim Q.toAffine ((ch i).func) H.ambientStructureMap
        Q.toAffine_comp
    have hChartCoordSpec : ∀ i,
        HasSmoothLocalEquations (affineSpaceProjection k (ULift.{u, 0} (Fin (Q.dim + 1))))
          (basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
          (Q.degree7 + 1) :=
      fun i => basic_open_embedding_local_coordinates hSmooth31 k Q.dim Q.degree7 Q.toAffine
        ((ch i).func) Q.homogeneous3
    have hBasicTaggedClosedImmersion : IsClosedImmersion
        (coproductSliceMap k (Q.dim + 1) e (fun i => (H.ambient2.basicOpen ((ch i).func)).toScheme)
          (fun i => basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      isClosedImmersion_coproductSliceMap k (Q.dim + 1) e he
        (fun i => (H.ambient2.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
    have hBasicCombinedClosedImmersion : IsClosedImmersion
        (reindexedCoproductSliceMap k (Q.dim + 1) e (fun i => (H.ambient2.basicOpen ((ch i).func)).toScheme)
          (fun i => basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      inferInstance
    refine ⟨Q.degree7 + 1 + 1, Q.dim + 1 + 1,
      reindexedCoproductSliceMap k (Q.dim + 1) e (fun i => (H.ambient2.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom),
      by omega, by omega, hBasicCombinedClosedImmersion, ?_, ?_⟩
    · refine reindexedCoproductSliceMap_projection k (Q.dim + 1) e
        (fun i => (H.ambient2.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (H.ambient2.basicOpen ((ch j).func)).toScheme) i ≫
          ((openCoproductMap H.ambient2 fun j => H.ambient2.basicOpen ((ch j).func)) ≫
            H.ambientStructureMap) =
          (basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
            (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            affineSpaceProjection k (ULift.{u, 0} (Fin (Q.dim + 1)))
      rw [hChartComp i]
      simp
    · exact smooth_coordinates_reindexed_slices hSmooth31 k (Q.dim + 1) (Q.degree7 + 1) e he
        (fun i => (H.ambient2.basicOpen ((ch i).func)).toScheme)
        (fun i => basicOpenReciprocalEmbedding k Q.dim Q.toAffine ((ch i).func) ≫
          (affineSpaceReindexIso (liftedFinSumEquiv.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
        hChartCoordSpec

theorem common_affine_embedding_refinement
    (hS : EventualAffineEmbeddingProperty.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (k : Type u) [Field k] [CharZero k]
    (hNormalCrossings2 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → IsSimpleNormalCrossings q [])
    (Y V : Scheme.{u}) (hDimY : Y ⟶ Spec (CommRingCat.of k))
    (hDimV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.LocallyOfFiniteType hDimV] [AlgebraicGeometry.QuasiCompact hDimV]
    (G : EmbeddingDatum k Y hDimY) (P : HomogeneousAffineEmbedding G)
    (H : EmbeddingDatum k V hDimV) (Q : HomogeneousAffineEmbedding H)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ hDimY = hDimV) :
    ∃ (V'' : Scheme.{u}) (hValidShrink : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType hValidShrink ∧ AlgebraicGeometry.QuasiCompact hValidShrink ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ hDimV = hValidShrink ∧
      (∃ (G' : EmbeddingDatum k V'' hValidShrink) (f : G'.ambient2 ⟶ G.ambient2),
        Nonempty (HomogeneousAffineEmbedding G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.ambientStructureMap = G'.ambientStructureMap ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : EmbeddingDatum k V'' hValidShrink) (g : H'.ambient2 ⟶ H.ambient2),
        Nonempty (HomogeneousAffineEmbedding H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.ambientStructureMap = H'.ambientStructureMap ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have hVCompact : CompactSpace ↥V := inferInstance
  have hch : ∀ y : ↥V, Nonempty (SmoothPullbackPresentation P H u r y) := fun y =>
    smooth_pullback_presentation_nonempty hS hSmooth31 k Y V hDimY hDimV G P H u r hu y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥V => ((((hch y).some.domainOpen) : V.Opens) : Set ↥V))
    (fun y => ((hch y).some.domainOpen).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hch x).some.mem_domain⟩)
  have hfin : Fintype { y : ↥V // y ∈ t } := FinsetCoe.fintype t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : { y : ↥V // y ∈ t }, ((hch i.1).some).threshold ≤ N :=
    ⟨Finset.univ.sup fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold,
      fun i => Finset.le_sup
        (f := fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold) (Finset.mem_univ i)⟩
  refine common_affine_embedding_refinement_aux hSmooth31 k hNormalCrossings2 Y V hDimY hDimV G P H Q u r hu
    { y : ↥V // y ∈ t } (fun i => i.1) (fun i => (hch i.1).some) N hN ?_
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

end SchemeGeometry

end
