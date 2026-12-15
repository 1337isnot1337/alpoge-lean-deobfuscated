/- Reading edition
Combines boundary lifting, base change, and induction hypotheses to establish
compatibility of a boundary resolution step with smooth pullback under the stated prefix
conditions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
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

namespace BoundaryStepCompatibility

structure IdentityBlowupOffCenter : Prop where
  identity_transform_comap_off_center :
    ∀ (T : ResolutionProblem.{u}) (_hV : T.Valid3) (hOrderBounded : T.OrderBoundedByMult) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (boundaryComponentIdeal T j hj).comap h = ⊤ →
      (identityBlowupTransformIdeal T j hj).comap h = (identityPullbackIdeal T).comap h
  identity_boundary_comap_off_center :
    ∀ (T : ResolutionProblem.{u}) (_hV : T.Valid3) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (boundaryComponentIdeal T j hj).comap h = ⊤ →
      ResolutionProblem.BoundaryEquiv
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((identityBlowupBoundary T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((identityPullbackBoundary T).eraseIdx j)))

structure BoundaryStepPullbackHypotheses (hres : BlowupRestrictionProperty.{u})
    (L : ResolutionAlgorithm.{u}) (j : ℕ) : Prop where
  stepCase :
    ∀ (T : ResolutionProblem.{u}) (_hV : T.Valid3) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.structureMap2 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
        (orderLocus T.ideal T.mult).Nonempty →
        orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
        ∀ (B' : BlowupSequence2 Y), B'.length = 0 →
          isPullbackAfterOmittingEmptyCenters h B' (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2)
  sequence_compat_of_zero_lengths :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : BlowupSequence2 X') (B : BlowupSequence2 X),
      B'.length = 0 → B.length = 0 → isPullbackAfterOmittingEmptyCenters φ B' B
  standardCompat :
    ∀ (A B : ResolutionProblem.{u}) (φ : A.scheme ⟶ B.scheme) (hResA2 : A.Resolution3) (hResB : B.Resolution3),
      isPullbackAfterOmittingEmptyCenters φ hResA2.toBlowupSequence2 hResB.toBlowupSequence2 →
      isPullbackAfterOmittingEmptyCenters φ (MarkedBlowupSequenceData.ofMarkedSequence hResA2).toBlowupSequenceData.toBlowupSequence
        (MarkedBlowupSequenceData.ofMarkedSequence hResB).toBlowupSequenceData.toBlowupSequence

structure BoundaryStepInductionHypotheses (n : ℕ) (L : ResolutionAlgorithm.{u}) (j : ℕ) : Prop where
  hInduct5 :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (hCosupportNonempty : (orderLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (hComapNeTop : (boundaryComponentIdeal T j hj).comap h = ⊤)
      (hZEq5 : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 = ⊤),
      isPullbackAfterOmittingEmptyCenters
        (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
          (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
        (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)).toBlowupSequence2
        (L (boundaryProblemOfNonTop T j hj)).toBlowupSequence2
  hInductAux :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (hCosupportNonempty : (orderLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      isPullbackAfterOmittingEmptyCenters
        (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩)
          (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
        (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)).toBlowupSequence2
        (L (boundaryProblemOfTop T j hj)).toBlowupSequence2
  hInductMain :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (hCosupportNonempty : (orderLocus T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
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
      (hComapNeTop : (boundaryComponentIdeal T j hj).comap h ≠ ⊤)
      (hZEq5 : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
        (boundaryComponentIdeal T j hj).comap h),
      isPullbackAfterOmittingEmptyCenters
        (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
          (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
        (L (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7)).toBlowupSequence2
        (L (boundaryProblemOfNonTop T j hj)).toBlowupSequence2

theorem boundary_step_smooth_pullback (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryBaseChangeHypotheses.{u}) (hSmoothFlat : SmoothFlatHypotheses.{u}) (n : ℕ) (L : ResolutionAlgorithm.{u})
    (j : ℕ) (hInductive : BoundaryStepPullbackHypotheses hres L j)
    (hNormalCrossings3 : BoundaryStepInductionHypotheses n L j)
    (hInduction11 : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      (orderLocus T.ideal T.mult).Nonempty → BoundaryStepBranchFormula hres L j T hV hj)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary)
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
    (hDimLe15 : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.pullbackAlong Y q h).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.pullbackAlong Y q h).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length) :
    isPullbackAfterOmittingEmptyCenters h
      (((resolutionComponents hres).stepAlgorithm L j
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2)
      (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2) := by
  classical
  have hMultEq : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult := rfl
  by_cases hcs : (orderLocus T.ideal T.mult).Nonempty
  · by_cases hcs' : (orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult).Nonempty
    · have hBoundaryComp : boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7
          = (boundaryComponentIdeal T j hj).comap h :=
        hbc.baseChangeStd T hV Y q h hq E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV'
      have hNoetherianT : AlgebraicGeometry.IsNoetherian T.scheme := is_noetherian_of_standard T hV
      have hNoetherianY : AlgebraicGeometry.IsNoetherian Y :=
        is_noetherian_of_standard ((T.pullbackAlong Y q h).withBoundary E') hV'
      have hFlatH : AlgebraicGeometry.Flat h := hSmoothFlat.smoothFlat T.scheme Y h inferInstance
      rw [stepAlgorithm_eq_boundaryStep hres L j T,
        stepAlgorithm_eq_boundaryStep hres L j ((T.pullbackAlong Y q h).withBoundary E')]
      rcases hInduction11 T hV hj hdim hO hDiffPower2 hcs with ⟨fibreInterpInt, hpr, hInterpSpec, heq⟩ | ⟨fibreInterpInt, hb, hpr, hInterpSpec, heq⟩
      · rcases hInduction11 ((T.pullbackAlong Y q h).withBoundary E') hV' hIndexLt7 hDimLe15 hOrderBound11 hDerivRatioTwo hcs' with
          ⟨hZ', hMismatchLe2, hBaseCase2, heq'⟩ | ⟨hZ', hb', hMismatchLe2, hBaseCase2, heq'⟩
        · rw [heq, heq', BlowupSequenceData.toMarked_toPrincipalization_eq,
            BlowupSequenceData.toMarked_toPrincipalization_eq]
          exact hAlgorithm.pullbackCompatibility T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hIndexLt7⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι h
            (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩)
              (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
            ((boundary_restriction_is_pullback hbc T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h
              (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (boundaryProblemOfTop T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))).toBlowupSequenceData
            hpr hMismatchLe2
            (hInductive.standardCompat
              (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7) (boundaryProblemOfTop T j hj)
              (boundaryRestrictionMap T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) Y h (E'.get ⟨j, hIndexLt7⟩)
                (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
              (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))
              (L (boundaryProblemOfTop T j hj))
              (hNormalCrossings3.hInductAux T hV hdim hO hDiffPower2 hj hcs Y q h hq E' hBoundaryEquiv hTakeEq2 hV'
                hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' fibreInterpInt hZ'))
        · refine absurd ?_ hZ'
          rw [hBoundaryComp, fibreInterpInt]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases hInduction11 ((T.pullbackAlong Y q h).withBoundary E') hV' hIndexLt7 hDimLe15 hOrderBound11 hDerivRatioTwo hcs' with
          ⟨hZ', hMismatchLe2, hBaseCase2, heq'⟩ | ⟨hZ', hb', hMismatchLe2, hBaseCase2, heq'⟩
        · have htop : (boundaryComponentIdeal T j hj).comap h = ⊤ := hBoundaryComp.symm.trans hZ'
          rw [heq, heq', BlowupSequenceData.toMarked_toPrincipalization_eq,
            BlowupSequenceData.toMarked_toPrincipalization_eq]
          refine isPullbackAfterOmittingEmptyCenters.prependIdentityBlowupOfComapTop ?_ (boundaryComponentIdeal T j hj) hb htop
          exact hAlgorithm.pullbackCompatibility T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hIndexLt7⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι h
            (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
              (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
            ((boundary_restriction_is_pullback hbc T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
              Y h (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))).toBlowupSequenceData
            hpr hMismatchLe2
            (hInductive.standardCompat
              (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7) (boundaryProblemOfNonTop T j hj)
              (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
                (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
              (L (boundaryProblemOfTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))
              (L (boundaryProblemOfNonTop T j hj))
              (hNormalCrossings3.hInduct5 T hV hdim hO hDiffPower2 hj hcs Y q h hq E' hBoundaryEquiv hTakeEq2 hV'
                hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' fibreInterpInt htop hZ'))
        · have hComapNeTop2 : (boundaryComponentIdeal T j hj).comap h ≠ ⊤ := fun hcc => hZ' (hBoundaryComp.trans hcc)
          have hComapProp : isBlowup (𝟙 Y) ((boundaryComponentIdeal T j hj).comap h) :=
            identity_blowup_of_boundary_comap hres hAlgorithm j T Y q h E' hV' hj hIndexLt7 hBoundaryComp
          rw [heq, heq', BlowupSequenceData.toMarked_toPrincipalization_eq,
            BlowupSequenceData.toMarked_toPrincipalization_eq,
            BlowupSequenceData.prepend_identity_blowup_congr hBoundaryComp hb' hComapProp]
          refine isPullbackAfterOmittingEmptyCenters.prependIdentityBlowup ?_ (boundaryComponentIdeal T j hj) hb hComapProp hComapNeTop2
          exact hAlgorithm.pullbackCompatibility T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hIndexLt7⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι h
            (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
              (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
            ((boundary_restriction_is_pullback hbc T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)
              Y h (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))).toBlowupSequenceData
            hpr hMismatchLe2
            (hInductive.standardCompat
              (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7) (boundaryProblemOfNonTop T j hj)
              (boundaryRestrictionMap T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) Y h
                (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq T j hj Y q h E' hIndexLt7 hTakeEq2))
              (L (boundaryProblemOfNonTop ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7))
              (L (boundaryProblemOfNonTop T j hj))
              (hNormalCrossings3.hInductMain T hV hdim hO hDiffPower2 hj hcs Y q h hq E' hBoundaryEquiv hTakeEq2 hV'
                hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' fibreInterpInt hComapNeTop2 hBoundaryComp))
    · have hempty : orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((resolutionComponents hres).stepAlgorithm L j
          ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2).length = 0 := by
        refine stepAlgorithm_length_zero_of_empty_locus hres n L j _ hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 ?_
        rw [hMultEq]
        exact hempty
      exact hInductive.stepCase T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : orderLocus T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have hOrderLocusEmpty : orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ := by
      rw [order_locus_eq_preimage_of_smooth hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2).length = 0 :=
      stepAlgorithm_length_zero_of_empty_locus hres n L j T hV hdim hO hDiffPower2 hj hempty
    have hlen' : (((resolutionComponents hres).stepAlgorithm L j
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2).length = 0 := by
      refine stepAlgorithm_length_zero_of_empty_locus hres n L j _ hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 ?_
      rw [hMultEq]
      exact hOrderLocusEmpty
    exact hInductive.sequence_compat_of_zero_lengths T.scheme Y h _ _ hlen' hlen

end BoundaryStepCompatibility

end SchemeGeometry

end
