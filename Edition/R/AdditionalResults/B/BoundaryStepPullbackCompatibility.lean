/- Reading edition
Combines boundary lift compatibility, base change hypotheses and separate formulas for
unit and nonunit component ideals to establish pullback compatibility of boundary steps.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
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

private theorem sequence_pullback_of_blowup_sequence {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : BlowupSequence2 X')
    (B : BlowupSequence2 X) (h : IsSequencePullback φ B' B) :
    IsSequencePullback φ (BlowupSequenceData.ofBlowupSequence B').toBlowupSequence (BlowupSequenceData.ofBlowupSequence B).toBlowupSequence := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hSeqDataLenAlt : (BlowupSequenceData.ofBlowupSequence B').toBlowupSequence.length = B'.length := by
    rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.ofBlowupSequence_length]
  have hSeqDataLen : (BlowupSequenceData.ofBlowupSequence B).toBlowupSequence.length = B.length := by
    rw [BlowupSequenceData.toBlowupSequence_length, BlowupSequenceData.ofBlowupSequence_length]
  refine ⟨by rw [hSeqDataLenAlt, hSeqDataLen, hlen], fun i hi => σ i (hi.trans_eq hSeqDataLenAlt), ?_, ?_, ?_⟩
  · simp only [BlowupSequenceData.toBlowupSequence_isoZero, BlowupSequenceData.ofBlowupSequence_isoZero]
    exact h0
  · intro i hi
    simp only [BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.ofBlowupSequence_map]
    exact hpb i (hi.trans_eq hSeqDataLenAlt)
  · intro i hi
    simp only [BlowupSequenceData.toBlowupSequence_center, BlowupSequenceData.ofBlowupSequence_center]
    exact hc i (hi.trans_eq hSeqDataLenAlt)

theorem IsSequencePullback.ofMarkedSequence {A B : ResolutionProblem.{u}} (φ : A.scheme ⟶ B.scheme)
    (hResA2 : A.Resolution3) (hResB : B.Resolution3)
    (h : IsSequencePullback φ hResA2.toBlowupSequence2 hResB.toBlowupSequence2) :
    IsSequencePullback φ (MarkedBlowupSequenceData.ofMarkedSequence hResA2).toBlowupSequenceData.toBlowupSequence
      (MarkedBlowupSequenceData.ofMarkedSequence hResB).toBlowupSequenceData.toBlowupSequence := by
  rw [MarkedBlowupSequenceData.ofMarkedSequence_toBlowupSequenceData hResA2,
    MarkedBlowupSequenceData.ofMarkedSequence_toBlowupSequenceData hResB]
  exact sequence_pullback_of_blowup_sequence φ _ _ h

theorem BlowupSequenceData.prepend_identity_blowup_congr {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (hEq72 : Z = Z')
    (hDataZ : isBlowup (𝟙 X) Z) (hZ' : isBlowup (𝟙 X) Z') (d : BlowupSequenceData X) :
    (BlowupSequenceData.prependIdentityBlowup Z hDataZ d).toBlowupSequence = (BlowupSequenceData.prependIdentityBlowup Z' hZ' d).toBlowupSequence := by
  subst hEq72
  rfl

structure SmoothFlatHypotheses : Prop where
  smoothFlat : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace BoundaryStepCompatibility

structure IdentityRestrictionCompatibility (n : ℕ) (L : ResolutionAlgorithm.{u}) (j : ℕ) : Prop where
  identity_restriction_base_change :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (hCosupportNonempty : (orderLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
      (hBoundaryRel2 : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
      (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
      (hDimLe16 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
      (hTargetCondition : ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult)
      (hTargetLocalCondition : ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
      (hIndexLt7 : j < E'.length)
      (hTargetCosupportNonempty : (orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (hNotTop : boundaryComponentIdeal T j hj = ⊤)
      (hZEq5 : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = ⊤),
      IsSequencePullback
        (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩)
          (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
        (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)).toBlowupSequence2
        (L (boundaryProblemOfTop T j hj)).toBlowupSequence2
  modified_restriction_base_change :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (hCosupportNonempty : (orderLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
      (_hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
      (hBoundaryRel2 : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
      (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
      (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
      (hDimLe16 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
      (hTargetCondition : ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult)
      (hTargetLocalCondition : ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
      (hIndexLt7 : j < E'.length)
      (hTargetCosupportNonempty : (orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty)
      (hNotTop : boundaryComponentIdeal T j hj ≠ ⊤)
      (hZEq5 : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
        (boundaryComponentIdeal T j hj).comap h),
      IsSequencePullback
        (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h (E'.get ⟨j, hIndexLt7⟩)
          (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
        (L (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)).toBlowupSequence2
        (L (boundaryProblemOfNonTop T j hj)).toBlowupSequence2

def BoundaryStepBranchFormula (hres : BlowupRestrictionProperty.{u}) (L : ResolutionAlgorithm.{u}) (j : ℕ)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := is_noetherian_of_standard T hV
  (boundaryComponentIdeal T j hj = ⊤ ∧
      ∃ (hpr : (MarkedBlowupSequenceData.ofMarkedSequence (L (boundaryProblemOfTop T j hj))).CentersAvoidComponents)
        (hMarkedAdmissible : (liftBoundaryResolution hres blowup_preserves_noetherian T j hj (identityPullbackIdeal T)
            (identityPullbackBoundary T) (L (boundaryProblemOfTop T j hj)) hpr).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
        buildResolution hres blowup_preserves_noetherian T (fun S _ => L S) j =
          ((liftBoundaryResolution hres blowup_preserves_noetherian T j hj (identityPullbackIdeal T)
              (identityPullbackBoundary T) (L (boundaryProblemOfTop T j hj)) hpr).toMarked
              T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2) ∨
    (boundaryComponentIdeal T j hj ≠ ⊤ ∧
      ∃ (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence (L (boundaryProblemOfNonTop T j hj))).CentersAvoidComponents)
        (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
            (liftBoundaryResolution hres blowup_preserves_noetherian T j hj (identityBlowupTransformIdeal T j hj)
              (identityBlowupBoundary T j hj) (L (boundaryProblemOfNonTop T j hj)) hpr)).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
        buildResolution hres blowup_preserves_noetherian T (fun S _ => L S) j =
          ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
              (liftBoundaryResolution hres blowup_preserves_noetherian T j hj (identityBlowupTransformIdeal T j hj)
                (identityBlowupBoundary T j hj) (L (boundaryProblemOfNonTop T j hj)) hpr)).toMarked
              T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2)

theorem boundary_step_sequence_pullback (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryBaseChangeHypotheses.{u}) (hSmoothFlat : SmoothFlatHypotheses.{u}) (n : ℕ) (L : ResolutionAlgorithm.{u})
    (j : ℕ) (hNormalCrossings3 : IdentityRestrictionCompatibility n L j)
    (hInduction11 : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      (orderLocus T.ideal T.mult).Nonempty → BoundaryStepBranchFormula hres L j T hV hj)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
    (hDimLe15 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length) :
    IsSequencePullback h
      (((resolutionComponents hres).stepAlgorithm L j
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2)
      (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := is_noetherian_of_standard T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.pullbackAlong Y q h).withBoundary E').scheme :=
    is_noetherian_of_standard _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := is_noetherian_of_standard _ hV'
  have : AlgebraicGeometry.Flat h := hSmoothFlat.smoothFlat T.scheme Y h inferInstance
  rw [stepAlgorithm_eq_boundaryStep hres L j ((T.pullbackAlong Y q h).withBoundary E'),
    stepAlgorithm_eq_boundaryStep hres L j T]
  by_cases hcs : orderLocus T.ideal T.mult = ∅
  · have hPullOrderEmpty : orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [order_locus_eq_preimage_of_smooth hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [boundary_step_of_empty_orderLocus hres blowup_preserves_noetherian
        ((T.pullbackAlong Y q h).withBoundary E') (fun S _ => L S) j hIndexLt7 hPullOrderEmpty,
      boundary_step_of_empty_orderLocus hres blowup_preserves_noetherian T
        (fun S _ => L S) j hj hcs]
    exact IsSequencePullback.of_length_zero h _ _ rfl rfl
  · have hOrderNonempty : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have hPullOrderNonempty : (orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := hOrderNonempty
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [order_locus_eq_preimage_of_smooth hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7
        = (boundaryComponentIdeal T j hj).comap h :=
      hbc.baseChangeStd T hV Y q h hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV'
    have hKeyT := hInduction11 T hV hj hdim hO hDiffPower2 hOrderNonempty
    have hKeyPull := hInduction11 ((T.pullbackAlong Y q h).withBoundary E') hV' hIndexLt7 hDimLe15 hOrderBound11 hDerivRatioTwo hPullOrderNonempty
    unfold BoundaryStepBranchFormula at hKeyT hKeyPull
    rcases hKeyT with ⟨hDataZ, hpr, hResCompat, hResSpec⟩ | ⟨hDataZ, hb, hpr, hResCompat, hResSpec⟩
    · rcases hKeyPull with ⟨hZ', hPullProp, hLenLe2, hPullSpec⟩ | ⟨hZ', hEtaMem9, hMismatchZero, hLenLe2, hEqFirst⟩
      · rw [hResSpec, hPullSpec, BlowupSequenceData.toMarked_toPrincipalization_eq,
          BlowupSequenceData.toMarked_toPrincipalization_eq]
        exact hAlgorithm.pullbackComparison _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι h
          (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩)
            (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
          ((boundary_restriction_is_pullback hbc T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
            (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)).flip)
          (MarkedBlowupSequenceData.ofMarkedSequence (L (boundaryProblemOfTop T j hj))).toBlowupSequenceData
          (MarkedBlowupSequenceData.ofMarkedSequence
            (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))).toBlowupSequenceData
          hpr hPullProp
          (IsSequencePullback.ofMarkedSequence _ _ _
            (hNormalCrossings3.identity_restriction_base_change T hV hdim hO hDiffPower2 hj hOrderNonempty Y q h hq E' hBoundaryEquiv hTakeEq2
              hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hPullOrderNonempty hDataZ hZ'))
      · exfalso
        have htc : (boundaryComponentIdeal T j hj).comap h = ⊤ := by
          rw [hDataZ]
          simp
        exact hZ' (hpre.trans htc)
    · rcases hKeyPull with ⟨hZ', hMismatchZero, hLenLe2, hEqFirst⟩ | ⟨hZEq5, hb', hPullProp, hLenLe2, hPullSpec⟩
      · have hcontra : (boundaryComponentIdeal T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (comap_ne_top_of_surjective hbc                  h (boundaryComponentIdeal T j hj) hDataZ)
      · rw [hResSpec, hPullSpec, BlowupSequenceData.toMarked_toPrincipalization_eq,
          BlowupSequenceData.toMarked_toPrincipalization_eq]
        have hIdMapProp : isBlowup (𝟙 Y) ((boundaryComponentIdeal T j hj).comap h) :=
          identity_blowup_of_boundary_comap hres hAlgorithm j T Y q h E' hV' hj hIndexLt7 hpre
        have hBoundaryCompat := hAlgorithm.pullbackComparison _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι h
          (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
            (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
          ((boundary_restriction_is_pullback hbc T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
            (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)).flip)
          (MarkedBlowupSequenceData.ofMarkedSequence (L (boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
          (MarkedBlowupSequenceData.ofMarkedSequence
            (L (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))).toBlowupSequenceData
          hpr hPullProp
          (IsSequencePullback.ofMarkedSequence _ _ _
            (hNormalCrossings3.modified_restriction_base_change T hV hdim hO hDiffPower2 hj hOrderNonempty Y q h hq E' hBoundaryEquiv hTakeEq2
              hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hPullOrderNonempty hDataZ hpre))
        have key := hBoundaryCompat.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb hIdMapProp
        rw [BlowupSequenceData.prepend_identity_blowup_congr hpre hb' hIdMapProp
          (liftBoundaryResolution hres blowup_preserves_noetherian
            ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7
            (identityBlowupTransformIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)
            (identityBlowupBoundary ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)
            (L (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)) hPullProp)]
        exact key

end BoundaryStepCompatibility

end SchemeGeometry

end
