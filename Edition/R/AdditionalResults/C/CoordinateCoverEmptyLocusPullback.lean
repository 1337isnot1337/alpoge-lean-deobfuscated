/- Reading edition
When the maximal order locus pulls back to the empty set under a smooth map, the trivial
length-zero sequence is a pullback of the coordinate cover algorithm output.
-/

import Mathlib
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.R.ResolutionAuxiliaryFacts
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.R.ReindexedStrictTransformPullbacks
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace CoordinateCoverStage

theorem pullback_empty_of_empty_order_locus
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
    (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : BlowupSequence2 Y) (hn : n.length = 0)
    (hempty : orderLocus (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    isPullbackAfterOmittingEmptyCenters φ n (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := h.valid.smooth
  refine reindexed_pullback_of_zero_length φ n
    (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 hn ?_
  intro i hi ψ hψ
  refine comap_eq_top_of_avoids_support ψ ((coordinateCoverAlgorithm hinv A T).toBlowupSequence2.center i) ?_
  intro y hy
  have hmem : ((coordinateCoverAlgorithm hinv A T).toBlowupSequence2.structureMap2 i).base (ψ.base y)
      ∈ orderLocus T.ideal T.mult :=
    ResolutionAuxiliaryFacts.center_support_maps_to_orderLocus T h.valid (coordinateCoverAlgorithm hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ orderLocus T.ideal T.mult := by
    have h1 : φ.base y
        = ((coordinateCoverAlgorithm hinv A T).toBlowupSequence2.structureMap2 i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := order_locus_comap_smooth T.base T.structureMap2 φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem pullback_empty_of_empty_order_locus_hyp
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u})
    (hCoverCenter3 : CoverCenterHypotheses hinv P A) (hABCompat : CoverDescentHypotheses hinv P A B)
    (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : BlowupSequence2 Y) (hn : n.length = 0)
    (hempty : orderLocus (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    isPullbackAfterOmittingEmptyCenters φ n (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 :=
  pullback_empty_of_empty_order_locus hinv P A T h Y φ n hn hempty

end CoordinateCoverStage

end SchemeGeometry
