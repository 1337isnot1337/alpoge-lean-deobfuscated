/- Reading edition
Combines boundary lift compatibility, branch formulas, and lower-dimensional tower
compatibility to compare boundary steps under the identity map and establish index shift
compatibility.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
import R.AdditionalResults.B.BoundaryIndexShiftViaIdentityPullback
import R.AdditionalResults.B.BoundaryStepPullbackCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.P.PrependingIdentityBlowupsToPullbacks
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem boundary_step_identity_pullback
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (hStructure11 : BoundaryStepCompatibility.IdentityBoundaryComparisonHypotheses.{u})
    (n : ℕ) (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O)
    (hInduction11 : ∀ (j : ℕ) (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      (orderLocus T.ideal T.mult).Nonempty → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.withBoundary L₁).Valid3) (hV₂ : (T.withBoundary L₂).Valid3) :
    IsSequencePullback (𝟙 T.scheme)
      (((resolutionComponents hres).stepAlgorithm L j₂ (T.withBoundary L₂)).toBlowupSequence2)
      (((resolutionComponents hres).stepAlgorithm L j₁ (T.withBoundary L₁)).toBlowupSequence2) := by
  classical
  by_cases hcs : (orderLocus T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      BoundaryStepCompatibility.is_noetherian_of_standard T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.withBoundary L₁).scheme :=
      BoundaryStepCompatibility.is_noetherian_of_standard _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.withBoundary L₂).scheme :=
      BoundaryStepCompatibility.is_noetherian_of_standard _ hV₂
    have hIdFlat : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have hj1Lt : j₁ < (T.withBoundary L₁).boundary.length := hj₁
    have hj2Lt : j₂ < (T.withBoundary L₂).boundary.length := hj₂
    have hpre : BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₁) j₁ hj1Lt =
        BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₂) j₂ hj2Lt :=
      BoundaryStepCompatibility.boundary_component_eq_of_get_eq T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := hInduction11 j₁ (T.withBoundary L₁) hV₁ hj1Lt hdim hO hDiffPower2 hcs
    have hs₂ : _ ∨ _ := hInduction11 j₂ (T.withBoundary L₂) hV₂ hj2Lt hdim hO hDiffPower2 hcs
    simp only [stepAlgorithm_eq_boundaryStep]
    rcases hs₁ with ⟨hFirst, hVAux, hEq1_2, he₁⟩ | ⟨hFirst, hb₁, hVAux, hEq1_2, he₁⟩
    · rcases hs₂ with ⟨hBoundaryTop2, hVAuxBound, hEq2_2, he₂⟩ | ⟨hBoundaryTop2, hb₂, hVAuxBound, hEq2_2, he₂⟩
      · have hIdxLt5 : IsSequencePullback (𝟙 T.scheme)
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian (T.withBoundary L₂) j₂ hj2Lt
              (BoundaryStepCompatibility.identityPullbackIdeal (T.withBoundary L₂))
              (BoundaryStepCompatibility.identityPullbackBoundary (T.withBoundary L₂))
              (L (BoundaryStepCompatibility.boundaryProblemOfTop (T.withBoundary L₂) j₂ hj2Lt)) hVAuxBound).toBlowupSequence
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian (T.withBoundary L₁) j₁ hj1Lt
              (BoundaryStepCompatibility.identityPullbackIdeal (T.withBoundary L₁))
              (BoundaryStepCompatibility.identityPullbackBoundary (T.withBoundary L₁))
              (L (BoundaryStepCompatibility.boundaryProblemOfTop (T.withBoundary L₁) j₁ hj1Lt)) hVAux).toBlowupSequence :=
          hAlgorithm.pullbackComparison T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((BoundaryStepCompatibility.boundary_restriction_is_pullback hbc (T.withBoundary L₁) j₁ hj1Lt
              (BoundaryStepCompatibility.identityPullbackIdeal (T.withBoundary L₁))
              (BoundaryStepCompatibility.identityPullbackBoundary (T.withBoundary L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id_of_get_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ hVAux hVAuxBound
            (IsSequencePullback.ofMarkedSequence
              (A := BoundaryStepCompatibility.boundaryProblemOfTop (T.withBoundary L₂) j₂ hj2Lt)
              (B := BoundaryStepCompatibility.boundaryProblemOfTop (T.withBoundary L₁) j₁ hj1Lt) _ _ _
              (BoundaryStepCompatibility.top_boundary_pullback_of_index_shift hres hAlgorithm n L O hL hbc hStructure11
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBoundaryEquiv hV₁ hdim hO hDiffPower2 hcs hV₂ hdim hO hDiffPower2 hcs hFirst))
        rw [he₁, he₂]
        simp only [BlowupSequenceData.toMarked_toPrincipalization_eq]
        exact hIdxLt5
      · exact absurd (hpre.symm.trans hFirst) hBoundaryTop2
    · rcases hs₂ with ⟨hBoundaryTop2, hVAuxBound, hEq2_2, he₂⟩ | ⟨hBoundaryTop2, hb₂, hVAuxBound, hEq2_2, he₂⟩
      · exact absurd (hpre.trans hBoundaryTop2) hFirst
      · have hcomap : (BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₁) j₁ hj1Lt).comap
            (𝟙 (T.withBoundary L₁).scheme) =
            BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₁) j₁ hj1Lt := by
          rw [Scheme.IdealSheafData.comap_id]
        have hCompIdealEq : BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₂) j₂ hj2Lt =
            (BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₁) j₁ hj1Lt).comap
              (𝟙 (T.withBoundary L₁).scheme) := hpre.symm.trans hcomap.symm
        have hIdComap : isBlowup (𝟙 (T.withBoundary L₁).scheme)
            ((BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₁) j₁ hj1Lt).comap
              (𝟙 (T.withBoundary L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have hIdxLt5 : IsSequencePullback (𝟙 T.scheme)
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian (T.withBoundary L₂) j₂ hj2Lt
              (BoundaryStepCompatibility.identityBlowupTransformIdeal (T.withBoundary L₂) j₂ hj2Lt)
              (BoundaryStepCompatibility.identityBlowupBoundary (T.withBoundary L₂) j₂ hj2Lt)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop (T.withBoundary L₂) j₂ hj2Lt)) hVAuxBound).toBlowupSequence
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian (T.withBoundary L₁) j₁ hj1Lt
              (BoundaryStepCompatibility.identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj1Lt)
              (BoundaryStepCompatibility.identityBlowupBoundary (T.withBoundary L₁) j₁ hj1Lt)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop (T.withBoundary L₁) j₁ hj1Lt)) hVAux).toBlowupSequence :=
          hAlgorithm.pullbackComparison T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((BoundaryStepCompatibility.boundary_restriction_is_pullback hbc (T.withBoundary L₁) j₁ hj1Lt
              (BoundaryStepCompatibility.identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj1Lt)
              (BoundaryStepCompatibility.identityBlowupBoundary (T.withBoundary L₁) j₁ hj1Lt) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (get_eq_comap_id_of_get_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ hVAux hVAuxBound
            (IsSequencePullback.ofMarkedSequence
              (A := BoundaryStepCompatibility.boundaryProblemOfNonTop (T.withBoundary L₂) j₂ hj2Lt)
              (B := BoundaryStepCompatibility.boundaryProblemOfNonTop (T.withBoundary L₁) j₁ hj1Lt) _ _ _
              (BoundaryStepCompatibility.non_top_boundary_pullback_of_index_shift hres hAlgorithm n L O hL hbc hStructure11
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBoundaryEquiv hV₁ hdim hO hDiffPower2 hcs hV₂ hdim hO hDiffPower2 hcs hFirst))
        have hfin : IsSequencePullback (𝟙 T.scheme)
            (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₂) j₂ hj2Lt) hb₂
              (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian (T.withBoundary L₂) j₂
                hj2Lt (BoundaryStepCompatibility.identityBlowupTransformIdeal (T.withBoundary L₂) j₂ hj2Lt)
                (BoundaryStepCompatibility.identityBlowupBoundary (T.withBoundary L₂) j₂ hj2Lt)
                (L (BoundaryStepCompatibility.boundaryProblemOfNonTop (T.withBoundary L₂) j₂ hj2Lt)) hVAuxBound)).toBlowupSequence
            (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal (T.withBoundary L₁) j₁ hj1Lt) hb₁
              (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian (T.withBoundary L₁) j₁
                hj1Lt (BoundaryStepCompatibility.identityBlowupTransformIdeal (T.withBoundary L₁) j₁ hj1Lt)
                (BoundaryStepCompatibility.identityBlowupBoundary (T.withBoundary L₁) j₁ hj1Lt)
                (L (BoundaryStepCompatibility.boundaryProblemOfNonTop (T.withBoundary L₁) j₁ hj1Lt)) hVAux)).toBlowupSequence := by
          rw [BlowupSequenceData.prepend_identity_blowup_congr hCompIdealEq hb₂ hIdComap
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian (T.withBoundary L₂) j₂ hj2Lt
              (BoundaryStepCompatibility.identityBlowupTransformIdeal (T.withBoundary L₂) j₂ hj2Lt)
              (BoundaryStepCompatibility.identityBlowupBoundary (T.withBoundary L₂) j₂ hj2Lt)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop (T.withBoundary L₂) j₂ hj2Lt)) hVAuxBound)]
          exact IsSequencePullback.prependIdentityBlowup hIdxLt5 _ hb₁ hIdComap
        rw [he₁, he₂]
        simp only [BlowupSequenceData.toMarked_toPrincipalization_eq]
        exact hfin
  · have hLocusEmpty : orderLocus T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact IsSequencePullback.of_length_zero _ _ _
      (stepAlgorithm_length_zero_of_empty_locus hres n L j₂ (T.withBoundary L₂) hV₂ hdim hO hDiffPower2
        hj₂ hLocusEmpty)
      (stepAlgorithm_length_zero_of_empty_locus hres n L j₁ (T.withBoundary L₁) hV₁ hdim hO hDiffPower2
        hj₁ hLocusEmpty)

theorem boundary_step_index_comparison
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (hStructure11 : BoundaryStepCompatibility.IdentityBoundaryComparisonHypotheses.{u})
    (n : ℕ) (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O)
    (hInduction11 : ∀ (j : ℕ) (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      (orderLocus T.ideal T.mult).Nonempty → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj) :
    BoundaryStepCompatibility.BoundaryStageComparison hres n L :=
  ⟨fun T hV hdim hO hDiffPower2 L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBoundaryEquiv hV₁ hV₂ =>
    boundary_step_identity_pullback hres hAlgorithm hbc hStructure11 n L O hL hInduction11 T hV hdim hO hDiffPower2
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq hBoundaryEquiv hV₁ hV₂⟩

theorem boundary_step_index_shift
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (hStructure11 : BoundaryStepCompatibility.IdentityBoundaryComparisonHypotheses.{u})
    (n : ℕ) (L O : ResolutionAlgorithm.{u}) (hL : TowerCompatibility (fun d => d < n) L O)
    (hInduction11 : ∀ (j : ℕ) (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      (orderLocus T.ideal T.mult).Nonempty → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj) :
    BoundaryIndexShiftCompatibility (fun d => d ≤ n) fun j => (resolutionComponents hres).stepAlgorithm L j :=
  BoundaryStepCompatibility.index_shift_compat_of_stage_comparison hres n L
    (boundary_step_index_comparison hres hAlgorithm hbc hStructure11 n L O hL hInduction11)

end SchemeGeometry

end
