/- Reading edition
Uses emptiness of the restricted order locus to show that lifted boundary resolutions
avoid the final boundary subscheme in both boundary cases.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace BoundaryStepCompatibility

theorem order_locus_disjoint_of_comap_empty
    {S X : Scheme.{u}} (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    (J : X.IdealSheafData) (m : ℕ) (h : orderLocus (J.comap ι) m = ∅) :
    orderLocus J m ∩ (↑(Scheme.Hom.ker ι).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hxNotMem
  have hRangeClosed : IsClosed (Set.range ⇑ι.base) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι).isClosed_range
  have hx1 : x ∈ closure (Set.range ⇑ι.base) := by
    rw [Scheme.Hom.support_ker ι] at hxNotMem
    exact hxNotMem
  rw [hRangeClosed.closure_eq] at hx1
  obtain ⟨y, hy⟩ := hx1
  have hxo : (m : ℕ∞) ≤ orderAt J x := hx
  have h3 : (m : ℕ∞) ≤ orderAt (J.comap ι) y := by
    refine le_trans ?_ (order_at_le_order_at_comap ι J y)
    rw [hy]
    exact hxo
  have h4 : y ∈ orderLocus (J.comap ι) m := h3
  rw [h] at h4
  exact h4

theorem lift_order_locus_disjoint_of_top
    (hres : BlowupRestrictionProperty.{u}) (hno : BlowupPreservesNoetherian.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hIdx8 : ∀ i < s.length,
      ∃ B : ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).obj
          (i + 1)).IdealSheafData,
        exceptionalIdeal
            ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).map i)
            ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).center i) ^ T.mult *
            B =
          (((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).controlledIdeal
              (identityPullbackIdeal T) T.mult i).comap
            ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).map i)))
    (hempty : orderLocus (s.ideal s.length) T.mult = ∅) :
    orderLocus
          ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).controlledIdeal
            T.ideal T.mult s.length)
          T.mult ∩
        (↑(Scheme.Hom.ker
              (boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr
                s.length)).support :
          Set ↥((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).obj s.length)) =
      ∅ := by
  have hIdealEq : identityPullbackIdeal T = T.ideal := by
    show T.ideal.comap (CategoryStruct.id T.scheme) = T.ideal
    simp
  have hcomap := lifted_ideal_comap_boundary_stage_map hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T)
    s hpr s.length le_rfl hIdx8
  have hControlledEq :
      (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).controlledIdeal
          T.ideal T.mult s.length =
        (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).controlledIdeal
          (identityPullbackIdeal T) T.mult s.length :=
    congrArg
      (fun I => (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).controlledIdeal
        I T.mult s.length) hIdealEq.symm
  refine order_locus_disjoint_of_comap_empty
    (boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr s.length) _ T.mult ?_
  rw [hControlledEq, hcomap]
  exact hempty

theorem lift_order_locus_disjoint_of_nonTop
    (hres : BlowupRestrictionProperty.{u}) (hno : BlowupPreservesNoetherian.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : isBlowup (CategoryStruct.id T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hIdx8 : ∀ i < s.length,
      ∃ B : ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).obj
          (i + 1)).IdealSheafData,
        exceptionalIdeal
            ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).map i)
            ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).center i) ^
              T.mult * B =
          (((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).controlledIdeal
              (identityBlowupTransformIdeal T j hj) T.mult i).comap
            ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).map i)))
    (hBlowupBoundary :
      (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
            (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).controlledIdeal
          T.ideal T.mult 1 =
        (identityBlowupTransformIdeal T j hj).comap
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).isoZero.hom)
    (hempty : orderLocus (s.ideal s.length) T.mult = ∅) :
    orderLocus
          ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
                (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s
                  hpr)).controlledIdeal
            T.ideal T.mult (s.length + 1))
          T.mult ∩
        (↑(Scheme.Hom.ker
              (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr
                s.length)).support :
          Set ↥((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).obj
            s.length)) =
      ∅ := by
  have h1 := BlowupSequenceData.prepend_identity_controlled_ideal_succ (boundaryComponentIdeal T j hj) hb
    (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
    T.ideal (identityBlowupTransformIdeal T j hj) T.mult hBlowupBoundary s.length
  have h2 := lifted_ideal_comap_boundary_stage_map hres hno T j hj (identityBlowupTransformIdeal T j hj)
    (identityBlowupBoundary T j hj) s hpr s.length le_rfl hIdx8
  refine order_locus_disjoint_of_comap_empty
    (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr s.length)
    _ T.mult ?_
  rw [h1, h2]
  exact hempty

end BoundaryStepCompatibility

end SchemeGeometry
