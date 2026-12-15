/- Reading edition
Tracks order loci through resolution stages to show that flat maps avoiding the original
order locus admit a zero-length sequence as the pullback after trimming.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.E.ExceptionalPowerQuotientOrderBound
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionRefinementTowerCompatibility
import R.AdditionalResults.R.ReindexedBlowupPullbacksAndAvoidedCenters
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.R.ReindexedPullbackDataRoundTrip
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace EmptyOrderLocusPullback2

private theorem step_maps_orderLocus {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p I m E) (hm : 1 ≤ m)
    (hSmooth31 : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (MarkedBlowupSequence.stageStructureMap s i))
    (hno : ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj2 i))
    (i : ℕ) (hi : i < s.length) (z : s.obj2 (i + 1))
    (hz : z ∈ orderLocus (s.ideal (i + 1)) m) :
    (s.stepMap2 i) z ∈ orderLocus (s.ideal i) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have := hSmooth31 i hi.le
  have := hno (i + 1) hi
  have hCenterNc : CenterHasNormalCrossings (MarkedBlowupSequence.stageStructureMap s i) (s.center i) (s.boundary i) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact s.component_union_has_normal_crossings i hi
  have hCenterSubOrder : (↑(s.center i).support : Set (s.obj2 i)) ⊆ orderLocus (s.ideal i) n :=
    (s.stepValid i hi).trans
      (order_locus_antitone_threshold (s.ideal i) (Nat.le_succ n))
  have hI : s.ideal i ≤ s.center i ^ n :=
    le_center_pow_of_order_locus (MarkedBlowupSequence.stageStructureMap s i) (s.center i) (s.ideal i)
      (s.boundary i) hCenterNc n hCenterSubOrder
  have hpb : isBlowup (s.stepMap2 i) (s.center i) := s.step_center_spec i hi
  have key := quotient_succ_locus_subset_preimage k
      (MarkedBlowupSequence.stageStructureMap s i) (s.stepMap2 i) (s.center i) (s.boundary i) hCenterNc hpb
      (s.ideal i) n hI
  have hmul : exceptionalIdeal (s.stepMap2 i) (s.center i) ^ n *
      (exceptionalIdeal (s.stepMap2 i) (s.center i) * s.ideal (i + 1))
      = (s.ideal i).comap (s.stepMap2 i) := by
    rw [← mul_assoc, ← pow_succ]
    exact s.idealStep i hi
  have heq := eq_exceptional_power_quotient (s.stepMap2 i) (s.center i) (s.ideal i) n hpb hI
      (exceptionalIdeal (s.stepMap2 i) (s.center i) * s.ideal (i + 1)) hmul
  have hz' : z ∈ orderLocus
      (exceptionalIdeal (s.stepMap2 i) (s.center i) * s.ideal (i + 1)) (n + 1) := by
    rw [mem_order_locus_iff] at hz ⊢
    exact hz.trans ((self_le_add_left _ _).trans
      (add_order_at_le_order_at_mul (exceptionalIdeal (s.stepMap2 i) (s.center i))
        (s.ideal (i + 1)) z))
  rw [heq] at hz'
  exact key hz'

private theorem stage_maps_orderLocus {T : ResolutionProblem.{u}} (hV : T.Valid3) (s : T.Resolution3) :
    ∀ i, i ≤ s.length → ∀ z : s.obj2 i,
      z ∈ orderLocus (s.ideal i) T.mult → (s.structureMap2 i) z ∈ orderLocus T.ideal T.mult := by
  have := hV.charZero
  intro i
  induction i with
  | zero =>
      intro _ z hz
      rw [ideal_zero_eq_comap s, MarkedBlowupSequence.stage_map_zero s, orderLocus_comap_iso] at hz
      rw [MarkedBlowupSequence.stage_map_zero s]
      exact hz
  | succ i ih =>
      intro hi z hz
      rw [MarkedBlowupSequence.proj_succ_base_apply]
      refine ih (Nat.le_of_succ_le hi) _ ?_
      exact step_maps_orderLocus s hV.one_le_mult
        (fun j hj => MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hV s j hj)
        (fun j hj => MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s j hj)
        i (Nat.lt_of_succ_le hi) z hz

theorem centers_avoid_empty_preimage
    {T : ResolutionProblem.{u}} (hV : T.Valid3) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    (hempty : (⇑h ⁻¹' orderLocus T.ideal T.mult) = ∅) (s : T.Resolution3) :
    ∀ i < s.length, ∀ z : s.obj2 i, z ∈ (s.center i).support →
      ∀ y : Y, h y ≠ (s.structureMap2 i) z := by
  intro i hi z hz y hy
  have hz' : z ∈ (↑((s.center i).support) : Set (s.obj2 i)) := hz
  have hzMemOrder : z ∈ orderLocus (s.ideal i) T.mult := s.stepValid i hi hz'
  have hStepAtZ := stage_maps_orderLocus hV s i hi.le z hzMemOrder
  rw [← hy] at hStepAtZ
  have hmem : y ∈ (⇑h ⁻¹' orderLocus T.ideal T.mult) := hStepAtZ
  rw [hempty] at hmem
  simp at hmem

theorem empty_pullback_of_orderLocus_disjoint
    {T : ResolutionProblem.{u}} (hV : T.Valid3) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat h]
    (hempty : (⇑h ⁻¹' orderLocus T.ideal T.mult) = ∅) (s : T.Resolution3)
    (B' : BlowupSequence2 Y) (hB' : B'.length = 0) :
    isPullbackAfterOmittingEmptyCenters h B' s.toBlowupSequence2 := by
  have hApplied := centers_avoid_empty_preimage hV h hempty s
  refine (ReindexedPullbackData.unround
      (ReindexedPullbackData.ofFlatAvoidance h (BlowupSequenceData.ofBlowupSequence s.toBlowupSequence2) ?_
        (BlowupSequenceData.ofBlowupSequence B') ?_)).is_reindexed_pullback
  · intro i hi z hz y
    rw [BlowupSequenceData.ofBlowupSequence_proj]
    exact hApplied i hi z hz y
  · exact hB'

theorem empty_boundary_step_pullback
    (hres : BlowupRestrictionProperty.{u})
    (L : ResolutionAlgorithm.{u}) (j : ℕ) (T : ResolutionProblem.{u})
    (hV : T.Valid3) (_hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (hStd2 : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
    (_hne : (orderLocus T.ideal T.mult).Nonempty)
    (hempty : orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅)
    (B' : BlowupSequence2 Y) (hB' : B'.length = 0) :
    isPullbackAfterOmittingEmptyCenters h B' ((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2 := by
  have := hV.charZero
  have := hV.smooth
  have hsub : (⇑h ⁻¹' orderLocus T.ideal T.mult) ⊆ ∅ := by
    intro y hy
    have hy' : y ∈ orderLocus (T.ideal.comap h) T.mult := by
      rw [order_locus_comap_smooth T.base T.structureMap2 h T.ideal T.mult]
      exact hy
    have hy2 : y ∈ orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult := hy'
    rw [hempty] at hy2
    exact hy2
  exact empty_pullback_of_orderLocus_disjoint hV h (Set.subset_empty_iff.mp hsub)
    ((resolutionComponents hres).stepAlgorithm L j T) B' hB'

end EmptyOrderLocusPullback2

end SchemeGeometry

end
