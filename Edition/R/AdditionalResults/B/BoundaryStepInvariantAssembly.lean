/- Reading edition
Combines blowup restriction, Noetherian preservation and normal crossings lifting to
establish the final boundary stage invariant and assemble the boundary step compatibility
conditions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.H.HypersurfaceCenterNormalCrossingsLift
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AdmissibleSequenceOrderBounds
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupPushforwardFlatPullback
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.B.BoundaryComponentIdealBaseChange
import R.AdditionalResults.U.UnitBoundaryIdealAtMultiplicityOne
import R.AdditionalResults.B.BoundaryErasureFieldBaseChange
import R.AdditionalResults.B.BoundaryResolutionOrderLocusAvoidance
import R.AdditionalResults.B.BoundaryComponentIdealBasics
import R.AdditionalResults.B.BoundaryStepPullbackCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftAdmissibilityCriteria
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.B.BoundaryStepStandardness
import R.AdditionalResults.L.LiftedBoundaryResolutionCompatibility
import R.AdditionalResults.O.OpenBoundaryStageCompatibility
import R.AdditionalResults.B.BoundaryStageInvariantForLiftedResolution
import R.AdditionalResults.I.IdentityBlowupBoundaryLiftCompatibility
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem identity_pullback_ideal_eq (T : ResolutionProblem.{u}) :
    BoundaryStepCompatibility.identityPullbackIdeal T = T.ideal := by
  show T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal
  exact Scheme.IdealSheafData.comap_id _

private theorem order_at_le_mult_of_order_bounded (T : ResolutionProblem.{u}) (hOrderBounded2 : T.OrderBoundedByMult) :
    ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := hOrderBounded2

private theorem iterated_power_bound_of_differential_power (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType) :
    ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult := by
  intro _
  exact hDiffPower2

private theorem boundary_stage_invariant_at_length (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hlift : CenterLiftsNormalCrossings.{u})
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hDiffPower2 : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (baseField2 : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents) :
    BoundaryStepCompatibility.BoundaryStageInvariant hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
      (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr s.length := by
  have hTransformedData : IteratedIdealPowerBound T.base T.structureMap2 (BoundaryStepCompatibility.identityPullbackIdeal T) T.mult := by
    rw [identity_pullback_ideal_eq]
    exact hDiffPower2
  have hSncBoundary : IsSimpleNormalCrossings T.structureMap2 (BoundaryStepCompatibility.identityPullbackBoundary T) := by
    rw [BoundaryStepCompatibility.identity_pullback_boundary_eq]
    exact hV.hChart8
  have hjLtLength : j < (BoundaryStepCompatibility.identityPullbackBoundary T).length := by
    rw [BoundaryStepCompatibility.identity_pullback_boundary_eq]
    exact hj
  have hGetEq : (BoundaryStepCompatibility.identityPullbackBoundary T)[j]'hjLtLength = T.boundary[j]'hj := by
    simp [BoundaryStepCompatibility.identity_pullback_boundary_eq T]
  have hlen : ((BoundaryStepCompatibility.identityPullbackBoundary T).eraseIdx j).length = T.boundary.length - 1 := by
    rw [BoundaryStepCompatibility.identity_pullback_boundary_eq]
    simp [List.length_eraseIdx, hj]
  have hTakeErase : List.take (T.boundary.length - 1) ((BoundaryStepCompatibility.identityPullbackBoundary T).eraseIdx j)
      = (BoundaryStepCompatibility.identityPullbackBoundary T).eraseIdx j := by
    rw [← hlen, List.take_length]
  exact BoundaryStepCompatibility.boundary_stage_invariant hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
    (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr hTransformedData hV.one_le_mult baseField2 hlift hSncBoundary hjLtLength hGetEq
    hTakeErase s.length le_rfl

theorem boundary_step_compatibility_of_blowups (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) : BoundaryLiftAdmissibility hres hno := by
  have hlift : CenterLiftsNormalCrossings.{u} := lift_center_normal_crossings
  exact
    { boundaryTransform := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ baseField2 inst s hpr
        have := inst
        exact BoundaryStepCompatibility.lift_admissible_of_component_top hres hno hlift T hV
          (order_at_le_mult_of_order_bounded T hOrderBounded2) (iterated_power_bound_of_differential_power T hV hDiffPower2) j hj hDataZ baseField2 s hpr
      liftStep := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ hb baseField2 inst s hpr
        have := inst
        exact BoundaryStepCompatibility.non_top_lift_marked_admissible hres hno hlift T hV
          (order_at_le_mult_of_order_bounded T hOrderBounded2) (iterated_power_bound_of_differential_power T hV hDiffPower2) j hj hDataZ hb baseField2
          s hpr
          (smooth_boundary_component T hV j hj)
          (boundary_component_normal_crossings T hV j hj)
          (boundary_support_subset_order_locus T hV j hj)
          (boundary_component_pow_dvd_ideal T hV j hj)
          (BoundaryStepCompatibility.boundaryComponentIdeal_preimage_isOpen T j hj
            (BoundaryStepCompatibility.component_support_matches_of_standard T hV j hj))
      stageCondition := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ
        exact BoundaryStepCompatibility.boundary_problem_nonTop_isStandard T hV hOrderBounded2 hDiffPower2 j hj hDataZ
      pointwiseCondition := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ baseField2 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact controlled_order_le_of_admissible T.base T.structureMap2 T.ideal T.mult T.boundary
          (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr)
          (BoundaryStepCompatibility.lift_admissible_of_component_top hres hno hlift T hV
            (order_at_le_mult_of_order_bounded T hOrderBounded2) (iterated_power_bound_of_differential_power T hV hDiffPower2) j hj hDataZ baseField2
            s hpr)
          (order_at_le_mult_of_order_bounded T hOrderBounded2) i
          (by rw [BoundaryStepCompatibility.lift_boundary_resolution_length]; exact hi) x
      boundedPointwiseCondition := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ hb baseField2 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact controlled_order_le_of_admissible T.base T.structureMap2 T.ideal T.mult T.boundary
          (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
            (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr))
          (BoundaryStepCompatibility.non_top_lift_marked_admissible hres hno hlift T hV
            (order_at_le_mult_of_order_bounded T hOrderBounded2) (iterated_power_bound_of_differential_power T hV hDiffPower2) j hj hDataZ hb baseField2
            s hpr
            (smooth_boundary_component T hV j hj)
            (boundary_component_normal_crossings T hV j hj)
            (boundary_support_subset_order_locus T hV j hj)
            (boundary_component_pow_dvd_ideal T hV j hj)
            (BoundaryStepCompatibility.boundaryComponentIdeal_preimage_isOpen T j hj
              (BoundaryStepCompatibility.component_support_matches_of_standard T hV j hj)))
          (order_at_le_mult_of_order_bounded T hOrderBounded2) i
          (by rw [BlowupSequenceData.prependIdentityBlowup_length, BoundaryStepCompatibility.lift_boundary_resolution_length]; exact hi) x
      lift_order_locus_disjoint_of_top := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ baseField2 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.locallyOfFiniteType
        have hSequenceSpec := boundary_stage_invariant_at_length hres hno hlift T hV hDiffPower2 j hj baseField2 s hpr
        exact BoundaryStepCompatibility.lift_order_locus_disjoint_of_top hres hno T j hj s hpr
          (fun i hi => hSequenceSpec.exceptional_factor_of_invariant i hi) hempty
      lift_order_locus_disjoint_of_nonTop := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ hb baseField2 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.locallyOfFiniteType
        obtain ⟨U₀, hU, hsupp, hOpenAux5, hinv⟩ :=
          BoundaryStepCompatibility.exists_non_top_open_stage_invariant hres hno hlift T hV
            (order_at_le_mult_of_order_bounded T hOrderBounded2) (iterated_power_bound_of_differential_power T hV hDiffPower2) j hj hDataZ hb baseField2
            s hpr
            (smooth_boundary_component T hV j hj)
            (boundary_component_normal_crossings T hV j hj)
            (boundary_support_subset_order_locus T hV j hj)
            (boundary_component_pow_dvd_ideal T hV j hj)
            (BoundaryStepCompatibility.boundaryComponentIdeal_preimage_isOpen T j hj
              (BoundaryStepCompatibility.component_support_matches_of_standard T hV j hj))
        exact BoundaryStepCompatibility.lift_order_locus_disjoint_of_nonTop hres hno T j hj hb s hpr
          (fun i hi => (hinv s.length le_rfl).exceptional_factor_of_invariant i hi)
          (BoundaryStepCompatibility.prepend_identity_controlled_ideal_one hres hno T j hj hb s hpr) hempty
      pullbackCompatibility := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact pushforward_reindexed_pullback hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      pullbackComparison := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact pushforward_sequence_pullback hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      sequenceCondition := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ baseField2 inst s hpr i hi
        have := inst
        exact BoundaryStepCompatibility.lifted_ideal_comap_of_component_top hres hno hlift T hV
          (order_at_le_mult_of_order_bounded T hOrderBounded2) (iterated_power_bound_of_differential_power T hV hDiffPower2) j hj hDataZ baseField2
          s hpr i hi
      boundedSequenceCondition := by
        intro T hV hOrderBounded2 hDiffPower2 j hj hDataZ hb baseField2 inst s hpr i hi
        have := inst
        exact BoundaryStepCompatibility.non_top_lift_controlled_ideal_comap hres hno hlift T hV
          (order_at_le_mult_of_order_bounded T hOrderBounded2) (iterated_power_bound_of_differential_power T hV hDiffPower2) j hj hDataZ hb baseField2
          s hpr
          (smooth_boundary_component T hV j hj)
          (boundary_component_normal_crossings T hV j hj)
          (boundary_support_subset_order_locus T hV j hj)
          (boundary_component_pow_dvd_ideal T hV j hj)
          (BoundaryStepCompatibility.boundaryComponentIdeal_preimage_isOpen T j hj
            (BoundaryStepCompatibility.component_support_matches_of_standard T hV j hj))
          i hi
      baseChangeCompatibility := by
        intro T hV L _ _ f hV' j hj hj'
        exact boundary_component_base_change T hV L f hV' j hj hj'
      morphismCompatibility := by
        intro T hV Y q h _ hq hV' j hj hj'
        exact boundary_component_smooth_pullback T hV Y q h hq hV' j hj hj'
      boundary_ideal_top_of_pushforward_one := by
        intro T hV j hj J hm hJProp hJCond
        exact BoundaryStepCompatibility.boundary_ideal_top_of_pushforward_one T hV j hj J hm hJProp hJCond }

end SchemeGeometry

end
