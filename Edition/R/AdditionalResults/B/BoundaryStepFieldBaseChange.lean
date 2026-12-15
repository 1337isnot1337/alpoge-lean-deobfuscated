/- Reading edition
Combines boundary lift compatibility, branch formulas, and restriction hypotheses to
establish pullback compatibility of boundary resolution steps under field extensions with
matching boundary prefixes.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.R.RemoveTrivialBlowupSteps
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
import R.AdditionalResults.B.BoundaryStepPullbackCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

noncomputable abbrev fieldBaseChangeProjection (T : ResolutionProblem.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.structureMap2 (SchemeGeometry.fieldSpecMap T.base K f)

theorem boundary_get_eq_comap_of_take_eq2 (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData) (hIndexLt7 : j < E'.length)
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary) :
    E'.get ⟨j, hIndexLt7⟩ = (T.boundary.get ⟨j, hj⟩).comap (fieldBaseChangeProjection T K f) := by
  have hj' : j < (T.baseChange2 K f).boundary.length := by
    have h := congrArg List.length hTakeEq2
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, hIndexLt7⟩ = (T.baseChange2 K f).boundary.get ⟨j, hj'⟩ :=
    get_eq_of_take_succ_eq E' (T.baseChange2 K f).boundary j hTakeEq2 hIndexLt7 hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (fieldBaseChangeProjection T K f)) T.boundary).length),
      (List.map (fun D => D.comap (fieldBaseChangeProjection T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (fieldBaseChangeProjection T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure BoundaryFieldBaseChangeHypotheses : Prop where
  standardBaseChange :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.baseChange2 K f).scheme.IdealSheafData) (m : ℕ),
      orderLocus ((T.baseChange2 K f).withBoundary E').ideal m =
        (fieldBaseChangeProjection T K f) ⁻¹' orderLocus T.ideal m
  baseChangeCompat :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (fieldBaseChangeProjection T K f)
  surjective_proj :
    ∀ (T : ResolutionProblem.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (fieldBaseChangeProjection T K f)
  charZeroBaseChange :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.baseChange2 K f).scheme.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary →
        ((T.baseChange2 K f).withBoundary E').Valid3 →
        BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
          (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f)

structure BoundaryRestrictionBaseChange (n : ℕ) (L : ResolutionAlgorithm.{u}) (j : ℕ) : Prop where
  identity_restriction_base_change :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (hCosupportNonempty : (orderLocus T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
      (hBoundaryRel2 : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
      (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
      (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
      (hDimLe16 : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
      (hTargetCondition : ((T.baseChange2 K f).withBoundary E').OrderBoundedByMult)
      (hTargetLocalCondition : ((T.baseChange2 K f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
      (hIndexLt7 : j < E'.length)
      (hTargetCosupportNonempty : (orderLocus ((T.baseChange2 K f).withBoundary E').ideal T.mult).Nonempty)
      (hNotTop : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤)
      (hZEq5 : BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 = ⊤),
      IsSequencePullback
        (BoundaryStepCompatibility.boundaryRestrictionMap T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
          (BoundaryStepCompatibility.identityPullbackBoundary T) (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f)
          (E'.get ⟨j, hIndexLt7⟩) (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2))
        (L (BoundaryStepCompatibility.boundaryProblemOfTop ((T.baseChange2 K f).withBoundary E') j hIndexLt7)).toBlowupSequence2
        (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).toBlowupSequence2
  modified_restriction_base_change :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
      (hOrder3 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
      (hCosupportNonempty : (orderLocus T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
      (hBoundaryRel2 : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
      (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
      (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
      (hDimLe16 : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
      (hTargetCondition : ((T.baseChange2 K f).withBoundary E').OrderBoundedByMult)
      (hTargetLocalCondition : ((T.baseChange2 K f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
      (hIndexLt7 : j < E'.length)
      (hTargetCosupportNonempty : (orderLocus ((T.baseChange2 K f).withBoundary E').ideal T.mult).Nonempty)
      (hNotTop : BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤)
      (hZEq5 : BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
        (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f)),
      IsSequencePullback
        (BoundaryStepCompatibility.boundaryRestrictionMap T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
          (BoundaryStepCompatibility.identityBlowupBoundary T j hj) (T.baseChange2 K f).scheme
          (fieldBaseChangeProjection T K f) (E'.get ⟨j, hIndexLt7⟩)
          (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2))
        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop ((T.baseChange2 K f).withBoundary E') j hIndexLt7)).toBlowupSequence2
        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).toBlowupSequence2

theorem boundary_step_sequence_base_change (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (hStrictCompat : BoundaryFieldBaseChangeHypotheses.{u}) (n : ℕ)
    (L : ResolutionAlgorithm.{u}) (j : ℕ) (hNormalCrossings3 : BoundaryRestrictionBaseChange n L j)
    (hBoundaryEntry : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      orderLocus T.ideal T.mult ≠ ∅ → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hDimLe15 : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.baseChange2 K f).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.baseChange2 K f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length) :
    IsSequencePullback (fieldBaseChangeProjection T K f)
      (((resolutionComponents hres).stepAlgorithm L j ((T.baseChange2 K f).withBoundary E')).toBlowupSequence2)
      (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    BoundaryStepCompatibility.is_noetherian_of_standard T hV
  have hBaseChangeNoetherian : AlgebraicGeometry.IsNoetherian ((T.baseChange2 K f).withBoundary E').scheme :=
    BoundaryStepCompatibility.is_noetherian_of_standard _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.baseChange2 K f).scheme := hBaseChangeNoetherian
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.structureMap2 (fieldSpecMap T.base K f)) := hBaseChangeNoetherian
  have : AlgebraicGeometry.Flat (fieldBaseChangeProjection T K f) := hStrictCompat.baseChangeCompat T K f
  have : AlgebraicGeometry.Flat
      (show (T.baseChange2 K f).scheme ⟶ T.scheme from fieldBaseChangeProjection T K f) :=
    hStrictCompat.baseChangeCompat T K f
  have : AlgebraicGeometry.Flat
      (show ((T.baseChange2 K f).withBoundary E').scheme ⟶ T.scheme from
        fieldBaseChangeProjection T K f) := hStrictCompat.baseChangeCompat T K f
  have hBaseChangeSurjective : AlgebraicGeometry.Surjective (fieldBaseChangeProjection T K f) :=
    hStrictCompat.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.baseChange2 K f).scheme ⟶ T.scheme from fieldBaseChangeProjection T K f) :=
    hStrictCompat.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.baseChange2 K f).withBoundary E').scheme ⟶ T.scheme from
        fieldBaseChangeProjection T K f) := hStrictCompat.surjective_proj T K f
  have hMultEq : ((T.baseChange2 K f).withBoundary E').mult = T.mult := by
    rw [ResolutionProblem.with_boundary_mult, ResolutionProblem.base_change_mult]
  have hCosupportBaseChange : orderLocus ((T.baseChange2 K f).withBoundary E').ideal T.mult =
      (fieldBaseChangeProjection T K f) ⁻¹' orderLocus T.ideal T.mult :=
    hStrictCompat.standardBaseChange T hV K f E' T.mult
  by_cases hcs : orderLocus T.ideal T.mult = ∅
  · have hBaseChangeCosupportEq : orderLocus ((T.baseChange2 K f).withBoundary E').ideal
        ((T.baseChange2 K f).withBoundary E').mult = ∅ := by
      rw [hMultEq, hCosupportBaseChange, hcs]
      exact Set.preimage_empty
    exact IsSequencePullback.of_length_zero _ _ _
      (stepAlgorithm_length_zero_of_empty_locus hres n L j _ hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hBaseChangeCosupportEq)
      (stepAlgorithm_length_zero_of_empty_locus hres n L j T hV hdim hO hDiffPower2 hj hcs)
  · have hLocusNonempty : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have hLocusNonempty2 : (orderLocus ((T.baseChange2 K f).withBoundary E').ideal T.mult).Nonempty := by
      rw [hCosupportBaseChange]
      exact hLocusNonempty.preimage hBaseChangeSurjective.surj
    have hcs' : orderLocus ((T.baseChange2 K f).withBoundary E').ideal
        ((T.baseChange2 K f).withBoundary E').mult ≠ ∅ := by
      rw [hMultEq]
      exact Set.nonempty_iff_ne_empty.1 hLocusNonempty2
    have hpre : BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 =
        (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap (fieldBaseChangeProjection T K f) :=
      hStrictCompat.charZeroBaseChange T hV K f E' hBoundaryEquiv j hj hIndexLt7 hTakeEq2 hV'
    rw [stepAlgorithm_eq_boundaryStep hres L j ((T.baseChange2 K f).withBoundary E'),
      stepAlgorithm_eq_boundaryStep hres L j T]
    rcases BoundaryStepCompatibility.boundary_step_decomposition hres hAlgorithm L j T hV hj hO hDiffPower2 hcs with
      ⟨hDataZ, hpr, hDerived3, heq⟩ | ⟨hDataZ, hb, hpr, hDerived3, heq⟩
    · have hZ' : BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 = ⊤ := by
        rw [hpre, hDataZ]
        simp
        rfl
      rcases BoundaryStepCompatibility.boundary_step_decomposition hres hAlgorithm L j ((T.baseChange2 K f).withBoundary E')
          hV' hIndexLt7 hOrderBound11 hDerivRatioTwo hcs' with ⟨-, hPInvLe, hCases6, heq2⟩ | ⟨hZ2, -⟩
      · have hStep68 := hNormalCrossings3.identity_restriction_base_change T hV hdim hO hDiffPower2 hj hLocusNonempty K f E' hBoundaryEquiv
          hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hLocusNonempty2 hDataZ hZ'
        have hBoundaryAux := IsSequencePullback.ofMarkedSequence
          (BoundaryStepCompatibility.boundaryRestrictionMap T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) (T.baseChange2 K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hIndexLt7⟩)
            (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2))
          (L (BoundaryStepCompatibility.boundaryProblemOfTop ((T.baseChange2 K f).withBoundary E') j hIndexLt7))
          (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hStep68
        rw [heq hDerived3, heq2 hCases6, BlowupSequenceData.toMarked_toPrincipalization_eq,
          BlowupSequenceData.toMarked_toPrincipalization_eq]
        exact hAlgorithm.pullbackComparison T.scheme (T.baseChange2 K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hIndexLt7⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι
          (fieldBaseChangeProjection T K f)
          (BoundaryStepCompatibility.boundaryRestrictionMap T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) (T.baseChange2 K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hIndexLt7⟩)
            (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2))
          ((BoundaryStepCompatibility.boundary_restriction_is_pullback hbc T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) (T.baseChange2 K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hIndexLt7⟩)
            (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2)).flip)
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData
          (MarkedBlowupSequenceData.ofMarkedSequence
            (L (BoundaryStepCompatibility.boundaryProblemOfTop ((T.baseChange2 K f).withBoundary E') j hIndexLt7))).toBlowupSequenceData
          hpr hPInvLe hBoundaryAux
      · exact absurd hZ' hZ2
    · have hZ' : BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7 ≠ ⊤ := by
        rw [hpre]
        exact BoundaryStepCompatibility.comap_ne_top_of_surjective hbc (fieldBaseChangeProjection T K f)
          (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hDataZ
      rcases BoundaryStepCompatibility.boundary_step_decomposition hres hAlgorithm L j ((T.baseChange2 K f).withBoundary E')
          hV' hIndexLt7 hOrderBound11 hDerivRatioTwo hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, hPInvLe, hCases6, heq2⟩
      · exact absurd hZ2 hZ'
      · have hStep68 := hNormalCrossings3.modified_restriction_base_change T hV hdim hO hDiffPower2 hj hLocusNonempty K f E' hBoundaryEquiv
          hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hLocusNonempty2 hDataZ hpre
        have hBoundaryAux := IsSequencePullback.ofMarkedSequence
          (BoundaryStepCompatibility.boundaryRestrictionMap T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
            (BoundaryStepCompatibility.identityBlowupBoundary T j hj) (T.baseChange2 K f).scheme
            (fieldBaseChangeProjection T K f) (E'.get ⟨j, hIndexLt7⟩)
            (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2))
          (L (BoundaryStepCompatibility.boundaryProblemOfNonTop ((T.baseChange2 K f).withBoundary E') j hIndexLt7))
          (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hStep68
        have key : IsSequencePullback (fieldBaseChangeProjection T K f)
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian
              ((T.baseChange2 K f).withBoundary E') j hIndexLt7
              (BoundaryStepCompatibility.identityBlowupTransformIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7)
              (BoundaryStepCompatibility.identityBlowupBoundary ((T.baseChange2 K f).withBoundary E') j hIndexLt7)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop ((T.baseChange2 K f).withBoundary E') j hIndexLt7))
              hPInvLe).toBlowupSequence
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr).toBlowupSequence :=
          hAlgorithm.pullbackComparison T.scheme (T.baseChange2 K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, hIndexLt7⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, hIndexLt7⟩).subschemeι
            (fieldBaseChangeProjection T K f)
            (BoundaryStepCompatibility.boundaryRestrictionMap T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) (T.baseChange2 K f).scheme
              (fieldBaseChangeProjection T K f) (E'.get ⟨j, hIndexLt7⟩)
              (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2))
            ((BoundaryStepCompatibility.boundary_restriction_is_pullback hbc T j hj
              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
              (T.baseChange2 K f).scheme (fieldBaseChangeProjection T K f) (E'.get ⟨j, hIndexLt7⟩)
              (boundary_get_eq_comap_of_take_eq2 T j hj K f E' hIndexLt7 hTakeEq2)).flip)
            (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
            (MarkedBlowupSequenceData.ofMarkedSequence
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop ((T.baseChange2 K f).withBoundary E') j
                hIndexLt7))).toBlowupSequenceData
            hpr hPInvLe hBoundaryAux
        have hb2' : isBlowup (𝟙 ((T.baseChange2 K f).withBoundary E').scheme)
            (BoundaryStepCompatibility.boundaryComponentIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7) := hb2
        rw [hpre] at hb2'
        rw [heq hDerived3, heq2 hCases6, BlowupSequenceData.toMarked_toPrincipalization_eq,
          BlowupSequenceData.toMarked_toPrincipalization_eq,
          BlowupSequenceData.prepend_identity_blowup_congr hpre hb2 hb2'
            (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian
              ((T.baseChange2 K f).withBoundary E') j hIndexLt7
              (BoundaryStepCompatibility.identityBlowupTransformIdeal ((T.baseChange2 K f).withBoundary E') j hIndexLt7)
              (BoundaryStepCompatibility.identityBlowupBoundary ((T.baseChange2 K f).withBoundary E') j hIndexLt7)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop ((T.baseChange2 K f).withBoundary E') j hIndexLt7)) hPInvLe)]
        exact key.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb hb2'

theorem boundary_step_trimmed_base_change (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (hStrictCompat : BoundaryFieldBaseChangeHypotheses.{u}) (n : ℕ)
    (L : ResolutionAlgorithm.{u}) (j : ℕ) (hNormalCrossings3 : BoundaryRestrictionBaseChange n L j)
    (hInduction11 : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      orderLocus T.ideal T.mult ≠ ∅ → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj)
    (hStepCompat3 : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.dim ≤ n → T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType → j < T.boundary.length →
      ∀ i, i < ((resolutionComponents hres).stepAlgorithm L j T).length →
        ((((resolutionComponents hres).stepAlgorithm L j T).center i).support.carrier).Nonempty)
    (hProperCenters : ∀ (Y : Scheme.{u}) (s : BlowupSequence2 Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.trimUnitCenters.IsSequenceIso s)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
    (hTakeEq2 : List.take (j + 1) E' = List.take (j + 1) (T.baseChange2 K f).boundary)
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hDimLe15 : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
    (hOrderBound11 : ((T.baseChange2 K f).withBoundary E').OrderBoundedByMult)
    (hDerivRatioTwo : ((T.baseChange2 K f).withBoundary E').DifferentialPowerCondition hV'.locallyOfFiniteType)
    (hIndexLt7 : j < E'.length) :
    isPullbackAfterOmittingEmptyCenters (fieldBaseChangeProjection T K f)
      (((resolutionComponents hres).stepAlgorithm L j ((T.baseChange2 K f).withBoundary E')).toBlowupSequence2)
      (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2) := by
  have hstrict := boundary_step_sequence_base_change hres hAlgorithm hbc hStrictCompat n L j hNormalCrossings3 hInduction11
    T hV hdim hO hDiffPower2 hj K f E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7
  refine hstrict.trim_unit_centers.of_sequence_iso ?_
  refine hProperCenters _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
    (hStepCompat3 ((T.baseChange2 K f).withBoundary E') hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 i hi)

end SchemeGeometry
