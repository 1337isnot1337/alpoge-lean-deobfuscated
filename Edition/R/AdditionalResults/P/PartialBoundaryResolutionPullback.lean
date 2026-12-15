/- Reading edition
Constructs reindexed pullback data comparing partial boundary resolutions under smooth
pullback by counting the surviving entries of each boundary prefix.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.R.ReindexedBlowupPullbacksAndAvoidedCenters
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.R.RecursiveResolutionReindexedPullback
import R.AdditionalResults.S.SurvivingBoundaryIndexPullback
import R.AdditionalResults.B.BoundaryReindexingUnderBaseChange
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryPullbackComparison

theorem nonempty_partial_boundary_pullback
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg2 : ResolutionAlgorithm.{u})
    (hspec : ∀ i : ℕ, BoundaryPrefixCompatibility P i (A i) limitAlg2)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim)
    (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hDimLe17 : (BoundaryPullbackComparison.reducedPullbackProblem S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    Nonempty (ReindexedPullbackData q
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.survivingPrefixLength S q j)).toPrincipalization2.toBlowupSequence2
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).toPrincipalization2.toBlowupSequence2) := by
  classical
  have : AlgebraicGeometry.Flat q := inferInstance
  revert hj
  induction j with
  | zero =>
    intro _
    have hStartEq : CoordinateResolutionPullback.partialBoundaryResolution hinv T A S 0
        = SchemeGeometry.trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary :=
      CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero hinv T (fun S₀ _ i => A i S₀) S
    have hStepEq8 : CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.survivingPrefixLength S q 0)
        = SchemeGeometry.trivialMarkedData (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2
            (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal (BoundaryPullbackComparison.reducedPullbackProblem S q).mult
            (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary := by
      rw [BoundaryPullbackComparison.surviving_prefix_length_zero]
      exact CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero hinv T (fun S₀ _ i => A i S₀)
        (BoundaryPullbackComparison.reducedPullbackProblem S q)
    rw [hStartEq, hStepEq8]
    simp only [SchemeGeometry.MarkedBlowupSequenceData.toPrincipalization_tower]
    refine ⟨ReindexedPullbackData.ofFlatAvoidance q _ ?_ _ ?_⟩
    · intro i hi
      simp at hi
    · simp
  | succ j ih =>
    intro hj1
    have hjLt : j < S.boundary.length := Nat.lt_of_succ_le hj1
    obtain ⟨D⟩ := ih (Nat.le_of_succ_le hj1)
    have hFiniteType : AlgebraicGeometry.LocallyOfFiniteType
        ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).proj
            (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).length ≫ S.structureMap2) :=
      BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter S hV _ _ le_rfl
    have hLftReduced : AlgebraicGeometry.LocallyOfFiniteType
        ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
              (BoundaryPullbackComparison.survivingPrefixLength S q j)).proj
            (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
              (BoundaryPullbackComparison.survivingPrefixLength S q j)).length
          ≫ (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2) :=
      BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV'
        _ _ le_rfl
    have hm : 1 ≤ S.mult := hV.one_le_mult
    have hDimLe : (CoordinateCoverResolutionEquations.auxiliaryProblem S
          (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j) hFiniteType [] 0).dim ≤ T.dim :=
      hCoverCenter.auxiliary_problem_dim_le (T := T) hV (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j) hFiniteType [] 0 hDimMono2
    have hPAux :
        P (CoordinateCoverResolutionEquations.auxiliaryProblem S (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j) hFiniteType [] 0).dim :=
      hmono _ _ hDimLe hBase73
    have hVU := CoordinateResolutionPullback.auxiliary_problem_standard_nil_zero hCoverCenter S hV
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j) hFiniteType
    have hAuxReduced : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
            (BoundaryPullbackComparison.survivingPrefixLength S q j)) hLftReduced [] 0).dim ≤ T.dim :=
      hCoverCenter.auxiliary_problem_dim_le (T := T) hV'
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.survivingPrefixLength S q j))
        hLftReduced [] 0 hDimLe17
    have hPAuxReduced : P (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
            (BoundaryPullbackComparison.survivingPrefixLength S q j)) hLftReduced [] 0).dim :=
      hmono _ _ hAuxReduced hBase73
    have hVU' := CoordinateResolutionPullback.auxiliary_problem_standard_nil_zero hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV'
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.survivingPrefixLength S q j))
      hLftReduced
    have hOrderLe : ∀ x : ↥(BoundaryPullbackComparison.reducedPullbackProblem S q).scheme,
        orderAt (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
      fun x => CoordinateResolutionPullback.order_bound_smooth_pullback S q hV hO x
    have hResSucc : CoordinateResolutionPullback.partialBoundaryResolution hinv T A S (j + 1)
        = CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) S
            (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j) [] 0 j :=
      CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T (fun S₀ _ i => A i S₀) S j
    by_cases hjValid : (S.boundary[j]'hjLt).comap q = ⊤
    · have hIdxEq : BoundaryPullbackComparison.survivingPrefixLength S q (j + 1) = BoundaryPullbackComparison.survivingPrefixLength S q j :=
        BoundaryPullbackComparison.surviving_prefix_succ_of_top S q j hjLt hjValid
      rw [hResSucc, hIdxEq]
      have hjLt2 : j < ((CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).boundary
          (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).length).length :=
        lt_of_lt_of_le hjLt
          (BoundaryPullbackComparison.boundary_length_le_final_length S (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j))
      have hBoundTake : (((CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).boundary
              (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).length).get ⟨j, hjLt2⟩).comap D.finalMap
          = ⊤ := by
        rw [List.get_eq_getElem]
        exact BoundaryPullbackComparison.final_boundary_comap_of_top S q
          (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j)
          (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
            (BoundaryPullbackComparison.survivingPrefixLength S q j)) D hCoverCenter hV hV' j hjLt hjValid
      exact RecursiveResolutionPullback.exists_reindexed_pullback_recursive P A limitAlg2 j S q
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j)
        (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.survivingPrefixLength S q j))
        D hFiniteType hCoverCenter (hspec j) hV hm hO hPAux hVU hjLt2 hBoundTake hinv T hDimLe
    · have hIdxEq : CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
            (BoundaryPullbackComparison.survivingPrefixLength S q (j + 1))
          = CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) (BoundaryPullbackComparison.reducedPullbackProblem S q)
              (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
                (BoundaryPullbackComparison.survivingPrefixLength S q j)) [] 0 (BoundaryPullbackComparison.survivingPrefixLength S q j) := by
        rw [BoundaryPullbackComparison.surviving_prefix_succ_of_ne_top S q j hjLt hjValid]
        exact CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T (fun S₀ _ i => A i S₀)
          (BoundaryPullbackComparison.reducedPullbackProblem S q) (BoundaryPullbackComparison.survivingPrefixLength S q j)
      rw [hResSucc, hIdxEq]
      exact ⟨CoordinateResolutionSmoothPullback.survivingIndexPullbackData (P := P) (A := A) (limitAlg2 := limitAlg2) (j := j) (S := S)
        (q := q) (s := CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j)
        (s' := CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
          (BoundaryPullbackComparison.survivingPrefixLength S q j))
        (Datum2 := D) (hFiniteType := hFiniteType) (hLftReduced := hLftReduced) (hinv := hinv) (T := T)
        (hCoverCenter := hCoverCenter) (hspec := hspec j) (hSpecializes3 := hspec (BoundaryPullbackComparison.survivingPrefixLength S q j))
        (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hOrderLe := hOrderLe)
        (hj := hjLt) (hjValid := hjValid) (hPAux := hPAux) (hVU := hVU) (hPAuxReduced := hPAuxReduced) (hVU' := hVU')
        (hDimLe := hDimLe) (hAuxReduced := hAuxReduced)⟩

def partialBoundaryPullbackData
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg2 : ResolutionAlgorithm.{u})
    (hspec : ∀ i : ℕ, BoundaryPrefixCompatibility P i (A i) limitAlg2)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim)
    (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hDimLe17 : (BoundaryPullbackComparison.reducedPullbackProblem S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    ReindexedPullbackData q
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A (BoundaryPullbackComparison.reducedPullbackProblem S q)
        (BoundaryPullbackComparison.survivingPrefixLength S q j)).toPrincipalization2.toBlowupSequence2
      (CoordinateResolutionPullback.partialBoundaryResolution hinv T A S j).toPrincipalization2.toBlowupSequence2 :=
  (nonempty_partial_boundary_pullback P hmono A limitAlg2 hspec hshift hCoverCenter hinv T hBase73 S q hV hO hDimMono2 hV' hDimLe17
    j hj).some

end BoundaryPullbackComparison

end SchemeGeometry

end
