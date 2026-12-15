/- Reading edition
Under embedding independence, smooth pullback and nonunit center hypotheses, shows the
embedded blowup algorithm with a chosen embedding commutes with smooth affine pullbacks,
hence with affine open immersions and étale covers.
-/

import Mathlib
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.E.EventualAffineEmbeddingEquations
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.C.CommonSmoothAffineEmbeddingRefinement
import R.AdditionalResults.H.HomogeneousEmbeddingSelectorCompatibility
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.S.SurjectiveRefinementOfSequencePullbacks
import R.AdditionalResults.B.BlowupSequencePullbackLength
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem smooth_pullback_compat_affine (E : EmbeddedBlowupAlgorithm.{u}) (C : HomogeneousEmbeddingSelector.{u})
    (hinv : E.IsIndependentOfEmbedding) (hCompat15 : E.IsSmoothPullbackCompatible)
    (hExtend16 : E.HasNonunitCenters)
    (hS : EventualAffineEmbeddingProperty.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hNormalCrossings2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → IsSimpleNormalCrossings q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) (hDimV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.LocallyOfFiniteType hDimV] [AlgebraicGeometry.QuasiCompact hDimV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ hDimY = hDimV) :
    isPullbackAfterOmittingEmptyCenters u (E k V hDimV (C.embeddingData4 k V hDimV)) (E k Y hDimY (C.embeddingData4 k Y hDimY)) := by
  obtain ⟨V'', hValidShrink, c, hChartValid, hChartBound, hChartCondition, hChartMap, hChartEtale, hChartProp, hChartComparison2,
      ⟨G', f, hFSpec10, hFScale, hfcomp, hFBounded2⟩, ⟨H', g, hGSpec10, hScale5, hGComp, hGBounded⟩⟩ :=
    common_affine_embedding_refinement hS hSmooth31 k (fun A q hq => hNormalCrossings2 k A q hq)
      Y V hDimY hDimV (C.embeddingData4 k Y hDimY) (C.embeddingDatum k Y hDimY) (C.embeddingData4 k V hDimV) (C.embeddingDatum k V hDimV) u r hu
  have := hChartValid
  have := hChartBound
  have := hChartCondition
  have := hChartMap
  have := hChartEtale
  have := hChartProp
  have := hFScale
  have := hScale5
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : isPullbackAfterOmittingEmptyCenters (c ≫ u) (E k V'' hValidShrink G') (E k Y hDimY (C.embeddingData4 k Y hDimY)) :=
    hCompat15 k Y V'' hDimY hValidShrink (C.embeddingData4 k Y hDimY) G' f (c ≫ u) hfcomp hFBounded2
  have s2 : isPullbackAfterOmittingEmptyCenters c (E k V'' hValidShrink H') (E k V hDimV (C.embeddingData4 k V hDimV)) :=
    hCompat15 k V V'' hDimV hValidShrink (C.embeddingData4 k V hDimV) H' g c hGComp hGBounded
  have heq : (E k V'' hValidShrink G').IsSequenceIso (E k V'' hValidShrink H') :=
    hinv k V'' hValidShrink G' H' hFSpec10.some hGSpec10.some
  have s2' : IsSequencePullback c (E k V'' hValidShrink H') (E k V hDimV (C.embeddingData4 k V hDimV)) :=
    s2.is_sequence_pullback_of_surjective
      (fun i hi => hExtend16 k V hDimV (C.embeddingData4 k V hDimV) i hi)
  have hPullbackU : IsSequencePullback u ((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u)
      (E k Y hDimY (C.embeddingData4 k Y hDimY)) :=
    is_sequence_pullback_flat_pullback (E k Y hDimY (C.embeddingData4 k Y hDimY)) u
  have hB' : isPullbackAfterOmittingEmptyCenters u ((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u).trimUnitCenters
      (E k Y hDimY (C.embeddingData4 k Y hDimY)) := hPullbackU.trim_unit_centers
  have hPullbackC : IsSequencePullback c
      ((((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u).trimUnitCenters).flatPullback c)
      (((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u).trimUnitCenters) :=
    is_sequence_pullback_flat_pullback
      (((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u).trimUnitCenters) c
  have hC : isPullbackAfterOmittingEmptyCenters (c ≫ u)
      ((((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u).trimUnitCenters).flatPullback c)
      (E k Y hDimY (C.embeddingData4 k Y hDimY)) := hB'.comp_surjective_sequence_pullback hPullbackC
  have heq2 : (E k V'' hValidShrink G').IsSequenceIso
      ((((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u).trimUnitCenters).flatPullback c) := s1.unique_up_to_iso2 hC
  have hdesc : (E k V hDimV (C.embeddingData4 k V hDimV)).IsSequenceIso
      (((E k Y hDimY (C.embeddingData4 k Y hDimY)).flatPullback u).trimUnitCenters) :=
    IsSequencePullback.descend5 s2' hPullbackC (heq.symm.trans heq2)
  exact hB'.of_sequence_iso hdesc.symm

theorem with_selector_open_immersion_compat (E : EmbeddedBlowupAlgorithm.{u})
    (C : HomogeneousEmbeddingSelector.{u})
    (hinv : E.IsIndependentOfEmbedding) (hCompat15 : E.IsSmoothPullbackCompatible)
    (hExtend16 : E.HasNonunitCenters)
    (hS : EventualAffineEmbeddingProperty.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hNormalCrossings2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → IsSimpleNormalCrossings q []) :
    AffineOpenImmersionCompatibility (E.withEmbeddingSelector C.embeddingData4) := by
  intro k _ _ Y V hDimY hDimV _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact smooth_pullback_compat_affine E C hinv hCompat15 hExtend16 hS hSmooth31 hNormalCrossings2 k Y V hDimY hDimV
    φ 0 hφ

theorem with_selector_etale_cover_compat (E : EmbeddedBlowupAlgorithm.{u})
    (C : HomogeneousEmbeddingSelector.{u})
    (hinv : E.IsIndependentOfEmbedding) (hCompat15 : E.IsSmoothPullbackCompatible)
    (hExtend16 : E.HasNonunitCenters)
    (hS : EventualAffineEmbeddingProperty.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hNormalCrossings2 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → IsSimpleNormalCrossings q []) :
    AffineEtaleCoverCompatibility (E.withEmbeddingSelector C.embeddingData4) := by
  intro k _ _ Y W hDimY morphW _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : isPullbackAfterOmittingEmptyCenters φ (E k W morphW (C.embeddingData4 k W morphW)) (E k Y hDimY (C.embeddingData4 k Y hDimY)) :=
    smooth_pullback_compat_affine E C hinv hCompat15 hExtend16 hS hSmooth31 hNormalCrossings2 k Y W hDimY morphW
      φ 0 hφ
  exact hpb.is_sequence_pullback_of_surjective
    (fun i hi => hExtend16 k Y hDimY (C.embeddingData4 k Y hDimY) i hi)

end SchemeGeometry

end
