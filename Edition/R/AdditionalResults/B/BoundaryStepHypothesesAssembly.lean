/- Reading edition
Combines factorization of ideals through boundary powers, order invariance away from
exceptional loci and several compatibility packages to establish the boundary step
hypotheses, distance bounds and prefix and index shift compatibility of steps.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CompositeKernelSupportLifting
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryStepCompatibilityFromTowerData
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.E.EmptyOrderLocusSequencePullback
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.O.OrderLocusFieldBaseChange
import R.AdditionalResults.B.BoundaryStepBaseChangeCompatibility
import R.AdditionalResults.B.BoundaryRestrictionFieldBaseChange
import R.AdditionalResults.B.BoundaryComponentIdealsUnderFieldExtension
import R.AdditionalResults.B.BoundaryErasureFieldBaseChange
import R.AdditionalResults.B.BoundaryStepInvariantAssembly
import R.AdditionalResults.S.SubschemeComapPullbackSquare
import R.AdditionalResults.B.BoundaryStepSmoothPullbackAssembly
import R.AdditionalResults.L.LiftedBoundaryStageCompatibility
import R.AdditionalResults.B.BoundaryComponentResolutionLift
import R.AdditionalResults.B.BoundaryStepDivisorCompatibility
import R.AdditionalResults.B.BoundaryComponentIdealBasics
import R.AdditionalResults.I.IdentityBlowupBoundaryEquivalence
import R.AdditionalResults.S.SmoothBoundaryComponentPullback
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryRestrictionDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftAdmissibilityCriteria
import R.AdditionalResults.I.IdentityBlowupBoundaryBaseChange
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.B.BasicMorphismAxiomVerifications
import R.AdditionalResults.P.PushforwardBoundaryStageKernels
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.O.OrderLocusContainmentAlongBlowups
import R.AdditionalResults.I.IdealOrderOffExceptionalDivisor
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.R.ResolutionDimensionAndBoundaryEquivalence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem ideal_factors_boundary_power : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, hJSpec⟩ := boundary_component_pow_dvd_ideal T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact hJSpec

private theorem order_comap_away_exceptional : OrderPreservedOffExceptional.{u} := by
  delta OrderPreservedOffExceptional
  exact fun T hT X' π Z hπ x' hx' A =>
    orderAt_comap_off_exceptional T hT Z X' π hπ x' hx' A

private theorem boundary_base_change_hypotheses_hold (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian) :
    BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact comap_ne_top_of_surjective3
  · intro T hV Y q h inst hq m
    exact BoundaryStepCompatibility.order_locus_comap_of_smooth T hV Y q h hq m
  · exact BoundaryStepCompatibility.comap_subscheme_isPullback
  · exact BoundaryStepCompatibility.smooth_snd_of_is_pullback
  · exact BoundaryStepCompatibility.identity_transform_smooth_pullback ideal_factors_boundary_power identity_is_boundary_blowup
  · exact BoundaryStepCompatibility.identity_boundary_smooth_pullback ideal_factors_boundary_power
      identity_is_boundary_blowup
  · exact BoundaryStepCompatibility.boundary_component_comap_of_prefix_eq hAlgorithm

private theorem boundary_aux_hypotheses_hold (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian) :
    BoundaryFieldBaseChangeHypotheses.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact order_locus_base_change_with_boundary T hV K f E' m
  · exact flat_field_base_change_proj
  · exact surjective_field_base_change_proj
  · exact boundary_component_field_base_change hAlgorithm ResolutionProblem.standard_under_boundary_equiv

private theorem boundary_comap_hypotheses_hold : BoundaryStepCompatibility.BoundaryRestrictionAxioms.{u} := by
  refine ⟨comap_comp2, comap_field_base_change_ne_top, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' hIndexLt7 hD I₀ E₀ I₀' altBoundary hI hE
    obtain ⟨E'', e, hs, hBaseProp, h1, h2, h3, h4, h5, hExtraProp⟩ :=
      BoundaryStepCompatibility.restricted_dim_field_base_change T j hj K f E' hIndexLt7 hD I₀ E₀ I₀' altBoundary hI hE
    exact ⟨E'', e, hs, hBaseProp, h1.symm, h2, h3, h4, h5, hExtraProp⟩
  · intro T K inst1 inst2 f E'
    exact identity_ideal_field_base_change T K f E'
  · intro T j hj K inst1 inst2 f E' hBoundaryEquiv hTakeEq2 hIndexLt7
    exact BoundaryStepCompatibility.identity_boundary_erase_base_change T j hj K f E' hBoundaryEquiv hTakeEq2 hIndexLt7
  · intro T hV hO j hj K inst1 inst2 f E' hBoundaryEquiv hIndexLt7 hTakeEq2 hV' hpre
    exact BoundaryStepCompatibility.identity_transform_field_base_change ideal_factors_boundary_power identity_is_boundary_blowup T hV
      hO j hj K f E' hBoundaryEquiv.symm hIndexLt7 hTakeEq2 hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' hBoundaryEquiv hIndexLt7 hTakeEq2 hV' hpre
    exact BoundaryStepCompatibility.identity_boundary_field_base_change ideal_factors_boundary_power identity_is_boundary_blowup T hV hO
      j hj K f E' hBoundaryEquiv.symm hIndexLt7 hTakeEq2 hV' hpre

private theorem boundary_top_center_hypotheses_hold : BoundaryStepCompatibility.IdentityBlowupOffCenter.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact BoundaryStepCompatibility.identity_transform_comap_off_center ideal_factors_boundary_power
      identity_is_boundary_blowup T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact BoundaryStepCompatibility.identity_boundary_comap_off_center ideal_factors_boundary_power
      identity_is_boundary_blowup T hV j hj Y h htop

private theorem invariant_hypotheses_hold (hres : BlowupRestrictionProperty.{u}) :
    BoundaryDivisorCompatibility hres blowup_preserves_noetherian := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact BoundaryStepCompatibility.boundaryComponentIdeal_preimage_isOpen T j hj
      (BoundaryStepCompatibility.component_support_matches_of_standard T hV j hj)
  · intro T inst j hj s hpr hMarkedAdmissible
    exact BoundaryStepCompatibility.top_boundary_stage_zero_ker hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible
  · intro T inst j hj hb s hpr hMarkedAdmissible
    exact BoundaryStepCompatibility.non_top_boundary_stage_zero_ker hres blowup_preserves_noetherian T j hj hb s hpr
      hMarkedAdmissible
  · intro T hV j hj S
    exact BoundaryStepCompatibility.boundary_comap_smoothCartier T hV j hj S
  · intro T inst j hj s hpr hMarkedAdmissible t ht
    exact BoundaryStepCompatibility.boundary_support_subset_of_top hres blowup_preserves_noetherian T j hj s hpr
      hMarkedAdmissible t ht
  · intro T inst j hj hb s hpr hMarkedAdmissible t ht
    exact BoundaryStepCompatibility.boundary_support_subset_of_non_top hres blowup_preserves_noetherian T j hj hb s
      hpr hMarkedAdmissible t ht
  · intro T hV
    exact BoundaryStepCompatibility.one_le_mult_of_isStandard T hV
  · intro T hV hOrderBounded2 hDiffPower2 j hj hpre hNormalCrossings3 inst s hpr hMarkedAdmissible t ht
    exact BoundaryStepCompatibility.top_boundary_stage_ker_condition hres blowup_preserves_noetherian T hV
      hOrderBounded2 hDiffPower2 j hj hpre hNormalCrossings3 s hpr hMarkedAdmissible t ht
  · intro T hV hOrderBounded2 hDiffPower2 j hj hNonzero hb hNormalCrossings3 inst s hpr hMarkedAdmissible t ht
    exact BoundaryStepCompatibility.boundaryStage_ker_smooth_divisor hres blowup_preserves_noetherian
      order_comap_away_exceptional T hV hOrderBounded2 j hj hb hNormalCrossings3 s hpr hMarkedAdmissible
      (fun t _ => BoundaryStepCompatibility.boundary_stage_map_proj hres
        blowup_preserves_noetherian T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
        (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t) t ht
  · intro T inst j hj s hpr hMarkedAdmissible t
    exact BoundaryStepCompatibility.stage_structure_map_lift_of_top hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible t
  · intro T inst j hj hb s hpr hMarkedAdmissible t
    exact BoundaryStepCompatibility.stage_structure_map_lift_of_non_top hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible t
  · intro X Y f inst I
    exact ker_comp_support_subset I.subschemeι f
  · intro T hV j hj
    exact BoundaryStepCompatibility.boundaryComponentIdeal_support_subset T j hj

private theorem invariant_key_package (hres : BlowupRestrictionProperty.{u}) :
    BoundaryLiftHypotheses hres blowup_preserves_noetherian :=
  (boundary_step_compatibility_of_blowups hres blowup_preserves_noetherian).to_boundary_lift_hypotheses

theorem boundary_step_hypotheses_hold (hres : BlowupRestrictionProperty.{u}) :
    BoundaryStepCompatibility.BoundaryStepHypotheses hres := by
  have hResSpec := invariant_key_package hres
  have hAlgorithm := hResSpec.totoStepData
  refine
    { invariance := ?_
      baseChange := boundary_base_change_hypotheses_hold hres hAlgorithm
      morphismInstances := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      schemeFacts := boundary_top_center_hypotheses_hold
      stepCompat := boundary_aux_hypotheses_hold hres hAlgorithm
      identity_blowup_compatibility := BoundaryStepCompatibility.identity_blowup_compatibility
      auxiliaryFacts := boundary_comap_hypotheses_hold
      core := hResSpec
      resolutionCompat := invariant_hypotheses_hold hres }
  intro L j T hV hj Y q h inst hq E' hV' hNonzero hempty B' hB'
  exact EmptyOrderLocusPullback2.empty_boundary_step_pullback hres L j T hV hj Y q h hq E' hV'
    hNonzero hempty B' hB'

theorem distance_bounds_hold (hres : BlowupRestrictionProperty.{u}) :
    BoundaryLiftCompatibility hres blowup_preserves_noetherian :=
  (boundary_step_hypotheses_hold hres).totoStepData

theorem step_algorithm_prefix_compat (hres : BlowupRestrictionProperty.{u}) :
    ∀ (n : ℕ) (L O : ResolutionAlgorithm.{u}),
      TowerCompatibility (fun d => d < n) L O →
      ∀ (j : ℕ),
        BoundaryPrefixCompatibility (fun d => d ≤ n) j ((resolutionComponents hres).stepAlgorithm L j) L :=
  boundary_prefix_compatibility hres (boundary_step_hypotheses_hold hres)

theorem step_algorithm_index_shift_compat (hres : BlowupRestrictionProperty.{u}) :
    ∀ (n : ℕ) (L O : ResolutionAlgorithm.{u}),
      TowerCompatibility (fun d => d < n) L O →
      BoundaryIndexShiftCompatibility (fun d => d ≤ n) fun j => (resolutionComponents hres).stepAlgorithm L j :=
  boundary_index_shift_compatibility hres (boundary_step_hypotheses_hold hres)

end SchemeGeometry
