/- Reading edition
Proves the induced embedded algorithm is compatible with smooth pullback of embeddings and
with base change to field extensions, using congruence lemmas for algorithm outputs and
pullback relations.
-/

import Mathlib
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.E.EmbeddedSequenceInducedBaseChange
import R.AdditionalResults.E.EmbeddedSequenceFlatBaseChange
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.A.AffineEtaleCoversAfterFieldExtension
import R.AdditionalResults.B.BlowupSequencePullbackLength
import R.AdditionalResults.K.KernelIdealSheafFlatBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry

private theorem algorithm_output_congr_ideal (A : PrincipalizationAlgorithm.{u}) (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I J : X.IdealSheafData) (hIJ : I = J)
    (hI : SupportContainsNoComponent I) (hIndexJ : SupportContainsNoComponent J)
    (E : List X.IdealSheafData) (hE hSnc3 : IsSimpleNormalCrossings p E) :
    (A k X p I hI E hE).toBlowupSequence2 = (A k X p J hIndexJ E hSnc3).toBlowupSequence2 := by
  subst hIJ
  rfl

private theorem sequence_pullback_of_eq {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s1 s2 : BlowupSequence2 X'} {t : BlowupSequence2 X} (h : s1 = s2) (H : isPullbackAfterOmittingEmptyCenters φ s1 t) :
    isPullbackAfterOmittingEmptyCenters φ s2 t := by
  subst h
  exact H

theorem induced_alg_smooth_pullback
    (A : PrincipalizationAlgorithm.{u}) (hA : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : EmbeddingDatum k Y p) (D' : EmbeddingDatum k Y' p')
    (φ : D'.ambient2 ⟶ D.ambient2) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.ambientStructureMap = D'.ambientStructureMap)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    isPullbackAfterOmittingEmptyCenters ψ (inducedReducedAlgorithm A hw k Y' p' D')
      (inducedReducedAlgorithm A hw k Y p D) := by
  have : AlgebraicGeometry.Flat φ := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hKerEq14 : D'.emb.ker = D.emb.ker.comap φ :=
    ker_eq_comap_of_flat_pullback hsq.flip
  have hI' : SupportContainsNoComponent (D.emb.ker.comap φ) := hKerEq14 ▸ D'.kernel_eq
  have hSnc3 : IsSimpleNormalCrossings D'.ambientStructureMap
      (List.map (fun Z => Z.comap φ) ([] : List D.ambient2.IdealSheafData)) := D'.evalCompat
  have h0 := hA.smoothPullback k D.ambient2 D.ambientStructureMap D.emb.ker
      D.kernel_eq [] D.evalCompat D'.ambient2 D'.ambientStructureMap φ hφ hI' hSnc3
  have hpb : isPullbackAfterOmittingEmptyCenters φ (D'.toEmbeddedData A).blowupSequence (D.toEmbeddedData A).blowupSequence := by
    rw [EmbeddingDatum.toEmbeddedData_sequence, EmbeddingDatum.toEmbeddedData_sequence]
    exact sequence_pullback_of_eq
      (algorithm_output_congr_ideal A k D'.ambient2 D'.ambientStructureMap
        (D.emb.ker.comap φ) D'.emb.ker hKerEq14.symm hI' _ [] hSnc3 _) h0
  have hFlatRes : AlgebraicGeometry.Flat
      (show (D'.toEmbeddedData A).ambient2 ⟶ (D.toEmbeddedData A).ambient2 from φ) :=
    (inferInstance : AlgebraicGeometry.Flat φ)
  rw [inducedReducedAlgorithm_apply, inducedReducedAlgorithm_apply]
  exact (ofBlowupSequencePullback (D.toEmbeddedData A) (D'.toEmbeddedData A) φ ψ
    hsq.flip hpb).normalized_induced_sequence_compat _ _

theorem induced_alg_smooth_pullback_compat
    (A : PrincipalizationAlgorithm.{u}) (hA : PrincipalizationRequirements A) (hw : inducesBlowups A) :
    EmbeddedBlowupAlgorithm.IsSmoothPullbackCompatible (inducedReducedAlgorithm A hw) := by
  intro k _ _ Y Y' p p' _ _ _ _ _ _ _ _ D D' φ _ ψ hφ hsq
  exact induced_alg_smooth_pullback A hA hw k Y Y' p p' D D' φ ψ hφ hsq

theorem induced_alg_field_extension
    (A : PrincipalizationAlgorithm.{u}) (hA : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : EmbeddingDatum k Y p) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (baseChange2 p K)]
    (hKerEq14 : SupportContainsNoComponent (D.baseChangeEmbedding K).ker)
    (hNormalCrossings2 : IsSimpleNormalCrossings (baseChangeStructureMap D.ambientStructureMap K)
      ([] : List (baseChange2 D.ambientStructureMap K).IdealSheafData)) :
    haveI : AlgebraicGeometry.IsAffine (baseChange2 p K) := is_affine_base_change p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructureMap p K) :=
      locally_finite_type_base_change p K
    haveI : AlgebraicGeometry.QuasiCompact (baseChangeStructureMap p K) :=
      quasi_compact_base_change p K
    IsSequencePullback (baseChangeProjection p K)
      (inducedReducedAlgorithm A hw K (baseChange2 p K) (baseChangeStructureMap p K)
        (D.baseChangeDatum K hKerEq14 hNormalCrossings2))
      (inducedReducedAlgorithm A hw k Y p D) := by
  have : AlgebraicGeometry.IsAffine (baseChange2 p K) := is_affine_base_change p K
  have : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructureMap p K) :=
    locally_finite_type_base_change p K
  have : AlgebraicGeometry.QuasiCompact (baseChangeStructureMap p K) :=
    quasi_compact_base_change p K
  have : AlgebraicGeometry.IsAffine (baseChange2 D.ambientStructureMap K) :=
    EmbeddingDatum.is_affine_base_change_ambient D K
  have : AlgebraicGeometry.Smooth (baseChangeStructureMap D.ambientStructureMap K) :=
    EmbeddingDatum.smooth_base_change_ambient D K
  have : AlgebraicGeometry.LocallyOfFiniteType (baseChangeStructureMap D.ambientStructureMap K) :=
    EmbeddingDatum.locally_finite_type_changed_ambient D K
  have : AlgebraicGeometry.QuasiCompact (baseChangeStructureMap D.ambientStructureMap K) :=
    EmbeddingDatum.quasi_compact_base_change_ambient D K
  have : AlgebraicGeometry.Flat (baseChangeProjection D.ambientStructureMap K) := inferInstance
  have : AlgebraicGeometry.Surjective (baseChangeProjection p K) := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact (D.baseChangeEmbedding K) := inferInstance
  show IsSequencePullback (baseChangeProjection p K)
      (inducedReducedAlgorithm A hw K (baseChange2 p K) (baseChangeStructureMap p K)
        (D.baseChangeDatum K hKerEq14 hNormalCrossings2))
      (inducedReducedAlgorithm A hw k Y p D)
  have hKerEq5 : (D.baseChangeEmbedding K).ker
      = D.emb.ker.comap (baseChangeProjection D.ambientStructureMap K) :=
    ker_eq_comap_of_flat_pullback (D.is_pullback_base_change_embedding K).flip
  have hI' : SupportContainsNoComponent (D.emb.ker.comap (baseChangeProjection D.ambientStructureMap K)) :=
    hKerEq5 ▸ hKerEq14
  have hSnc3 : IsSimpleNormalCrossings (baseChangeStructureMap D.ambientStructureMap K)
      (List.map (fun Z => Z.comap (baseChangeProjection D.ambientStructureMap K))
        ([] : List D.ambient2.IdealSheafData)) := hNormalCrossings2
  have h0 := hA.base_change k D.ambient2 D.ambientStructureMap D.emb.ker D.kernel_eq
      [] D.evalCompat K (algebraMap k K) hI' hSnc3
  have hpb : isPullbackAfterOmittingEmptyCenters (baseChangeProjection D.ambientStructureMap K)
      ((D.baseChangeDatum K hKerEq14 hNormalCrossings2).toEmbeddedData A).blowupSequence
      (D.toEmbeddedData A).blowupSequence := by
    rw [EmbeddingDatum.toEmbeddedData_sequence, EmbeddingDatum.toEmbeddedData_sequence]
    exact sequence_pullback_of_eq
      (algorithm_output_congr_ideal A K (baseChange2 D.ambientStructureMap K)
        (baseChangeStructureMap D.ambientStructureMap K)
        (D.emb.ker.comap (baseChangeProjection D.ambientStructureMap K)) (D.baseChangeEmbedding K).ker
        hKerEq5.symm hI' _ [] hSnc3 _) h0
  have hFlatRes : AlgebraicGeometry.Flat
      (show ((D.baseChangeDatum K hKerEq14 hNormalCrossings2).toEmbeddedData A).ambient2 ⟶
          (D.toEmbeddedData A).ambient2 from baseChangeProjection D.ambientStructureMap K) :=
    (inferInstance : AlgebraicGeometry.Flat (baseChangeProjection D.ambientStructureMap K))
  rw [inducedReducedAlgorithm_apply, inducedReducedAlgorithm_apply]
  refine isPullbackAfterOmittingEmptyCenters.is_sequence_pullback_of_surjective ?_ ?_
  · exact (ofBlowupSequencePullback (D.toEmbeddedData A)
      ((D.baseChangeDatum K hKerEq14 hNormalCrossings2).toEmbeddedData A) (baseChangeProjection D.ambientStructureMap K)
      (baseChangeProjection p K) (D.is_pullback_base_change_embedding K).flip hpb).normalized_induced_sequence_compat _ _
  · intro i hi
    exact BlowupSequence2.trim_unit_centers_center_ne_top ((D.toEmbeddedData A).inducedSequence _) hi

theorem induced_alg_field_extension_compat
    (A : PrincipalizationAlgorithm.{u}) (hA : PrincipalizationRequirements A) (hw : inducesBlowups A) :
    EmbeddedBlowupAlgorithm.IsFieldExtensionCompatible (inducedReducedAlgorithm A hw) := by
  intro k _ _ Y p _ _ _ _ D K _ _ _ _ hKerEq14 hNormalCrossings2
  exact induced_alg_field_extension A hA hw k Y p D K hKerEq14 hNormalCrossings2

end SchemeGeometry
