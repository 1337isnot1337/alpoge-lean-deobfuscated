/- Reading edition
Bundles hypotheses for the resolution step and combines them with lower dimensional tower
compatibility to derive boundary prefix and index shift compatibility through the next
dimension.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.B.BoundaryStepBaseChangeCompatibility
import R.AdditionalResults.B.BoundaryStepSmoothPullbackReduction
import R.AdditionalResults.B.BoundaryStepSmoothPullbackAssembly
import R.AdditionalResults.M.MultiplicityOneBoundaryStepPushforward
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
import R.AdditionalResults.B.BoundaryStepDivisorCompatibility
import R.AdditionalResults.B.BoundaryIndexShiftViaIdentityPullback
import R.AdditionalResults.B.BoundaryStepIndexShiftCompatibility
import R.AdditionalResults.B.BoundaryStepPullbackCompatibility
import R.AdditionalResults.B.BoundaryRestrictionDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

structure BoundaryStepHypotheses (hres : BlowupRestrictionProperty.{u}) : Prop where
  invariance :
    ∀ (L : ResolutionAlgorithm.{u}) (j : ℕ) (T : ResolutionProblem.{u}), T.Valid3 →
      j < T.boundary.length →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        h ≫ T.structureMap2 = q →
        ∀ (E' : List Y.IdealSheafData),
          ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
          (orderLocus T.ideal T.mult).Nonempty →
          orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal T.mult = ∅ →
          ∀ (B' : BlowupSequence2 Y), B'.length = 0 →
            isPullbackAfterOmittingEmptyCenters h B' (((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2)
  baseChange : BoundaryBaseChangeHypotheses.{u}
  morphismInstances : SmoothFlatHypotheses.{u}
  schemeFacts : IdentityBlowupOffCenter.{u}
  stepCompat : BoundaryFieldBaseChangeHypotheses.{u}
  identity_blowup_compatibility : IdentityBoundaryComparisonHypotheses.{u}
  auxiliaryFacts : BoundaryRestrictionAxioms.{u}
  core : BoundaryLiftHypotheses hres blowup_preserves_noetherian
  resolutionCompat : BoundaryDivisorCompatibility hres blowup_preserves_noetherian

theorem BoundaryStepHypotheses.totoStepData {hres : BlowupRestrictionProperty.{u}}
    (hSmoothEtale : BoundaryStepHypotheses hres) :
    BoundaryLiftCompatibility hres blowup_preserves_noetherian :=
  hSmoothEtale.core.totoStepData

theorem BoundaryStepHypotheses.step_invariance {hres : BlowupRestrictionProperty.{u}}
    (hSmoothEtale : BoundaryStepHypotheses hres) (L : ResolutionAlgorithm.{u}) (j : ℕ) :
    BoundaryStepPullbackHypotheses hres L j :=
  empty_locus_compat_of_zero_pullback hres L j
    (fun T hV hj Y q h _ hq E' hV' hcs hcs' B' hB' =>
      hSmoothEtale.invariance L j T hV hj Y q h hq E' hV' hcs hcs' B' hB')

theorem BoundaryStepHypotheses.step_condition_of_nonempty_order_locus {hres : BlowupRestrictionProperty.{u}}
    (hSmoothEtale : BoundaryStepHypotheses hres) (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (_hL : TowerCompatibility (fun d => d < n) L O) :
    ∀ (j : ℕ) (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      (orderLocus T.ideal T.mult).Nonempty → BoundaryStepBranchFormula hres L j T hV hj := by
  intro j T hV hj hPdim hO hD hcs
  have : AlgebraicGeometry.IsNoetherian T.scheme := is_noetherian_of_standard T hV
  have h := boundary_step_decomposition hres hSmoothEtale.totoStepData L j T hV hj hO hD hcs.ne_empty
  rcases h with ⟨hDataZ, hpr, hGeneralPos, hOcticSplit⟩ | ⟨hDataZ, hb, hpr, hGeneralPos, hOcticSplit⟩
  · exact Or.inl ⟨hDataZ, hpr, hGeneralPos, hOcticSplit hGeneralPos⟩
  · exact Or.inr ⟨hDataZ, hb, hpr, hGeneralPos, hOcticSplit hGeneralPos⟩

end BoundaryStepCompatibility

private theorem step_base_change_of_tower_compat
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hbc : BoundaryStepCompatibility.BoundaryBaseChangeHypotheses.{u}) (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ) :
    BoundaryStepCompatibility.IdentityRestrictionCompatibility n L j := by
  constructor
  · intro T hV hdim hO hDiffPower2 hj hcs Y q h _ _ hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' hDataZ hZ'
    exact BoundaryStepCompatibility.identity_restriction_base_change hres hAlgorithm n L O hL j hbc T hV hdim hO hDiffPower2
      hj hcs Y q h hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' hDataZ hZ'
  · intro T hV hdim hO hDiffPower2 hj hcs Y q h _ _ hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' hDataZ hZ'
    exact BoundaryStepCompatibility.modified_restriction_base_change hres hAlgorithm n L O hL j hbc T hV hdim hO hDiffPower2
      hj hcs Y q h hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7 hcs' hDataZ hZ'

theorem boundary_prefix_compatibility
    (hres : BlowupRestrictionProperty.{u})
    (hSmoothEtale : BoundaryStepCompatibility.BoundaryStepHypotheses hres) :
    ∀ (n : ℕ) (L O : ResolutionAlgorithm.{u}),
      TowerCompatibility (fun d => d < n) L O →
      ∀ (j : ℕ),
        BoundaryPrefixCompatibility (fun d => d ≤ n) j ((resolutionComponents hres).stepAlgorithm L j) L := by
  intro n L O hL j
  have hBoundaryStep : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      (orderLocus T.ideal T.mult).Nonempty → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj :=
    fun T hV hj hdim hO hDiffPower2 hcs => hSmoothEtale.step_condition_of_nonempty_order_locus n L O hL j T hV hj hdim hO hDiffPower2 hcs
  have hBoundaryStep2 : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3) (hj : j < T.boundary.length),
      T.dim ≤ n → T.OrderBoundedByMult → T.DifferentialPowerCondition hV.locallyOfFiniteType →
      orderLocus T.ideal T.mult ≠ ∅ → BoundaryStepCompatibility.BoundaryStepBranchFormula hres L j T hV hj :=
    fun T hV hj hdim hO hDiffPower2 hcs =>
      hBoundaryStep T hV hj hdim hO hDiffPower2 (Set.nonempty_iff_ne_empty.mpr hcs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV hdim hO hDiffPower2 hj K _ _ f E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7
    have hjLen : j < E'.length := hIndexLt7
    exact BoundaryStepCompatibility.stepAlgorithm_fieldBaseChange_related hres hSmoothEtale.totoStepData hSmoothEtale.baseChange
      hSmoothEtale.stepCompat hSmoothEtale.auxiliaryFacts n L O hL j hBoundaryStep2 T hV hdim hO hDiffPower2 hj K f E' hBoundaryEquiv hTakeEq2
      hV' hDimLe15 hOrderBound11 hDerivRatioTwo hjLen
  · intro T hV hdim hO hDiffPower2 hj K _ _ f E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7
    have hjLen : j < E'.length := hIndexLt7
    exact BoundaryStepCompatibility.stepAlgorithm_fieldBaseChange_pullback hres hSmoothEtale.totoStepData
      hSmoothEtale.baseChange hSmoothEtale.stepCompat hSmoothEtale.auxiliaryFacts n L O hL j hBoundaryStep2 T hV hdim hO hDiffPower2 hj K f E'
      hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hjLen
  · intro T hV hdim hO hDiffPower2 hj i hi x
    exact stepAlgorithm_order_le_mult hres hSmoothEtale.totoStepData n L j T hV hdim hO hDiffPower2 hj i hi x
  · intro T hV hdim hO hDiffPower2 hj i hi
    exact stepAlgorithm_centers_nonempty hres hSmoothEtale.totoStepData n L O hL j T hV hdim hO hDiffPower2
      hj i hi
  · intro T hV hdim hO hDiffPower2 hj hm J hJProp hSubst hStepAux
    exact boundary_step_pushforward_mult_one hres hSmoothEtale.totoStepData n L O hL j T hV hdim hO
      (fun _ => hDiffPower2) hj hm J hJProp hSubst hStepAux
  · intro T hV hdim hO hDiffPower2 hj
    obtain ⟨D, b, h1, h2, h3, h4, h5, hDecomp, h7⟩ :=
      step_algorithm_boundary_sequence hres hSmoothEtale.totoStepData hSmoothEtale.resolutionCompat n L O hL j T hV hdim hO
        hDiffPower2 hj
    refine ⟨D, b, h1, h2, h3, h4, ?_, hDecomp, ?_⟩
    · intro t ht hb
      exact h5 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
    · intro t ht hb
      exact h7 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
  · intro T hV hdim hO hDiffPower2 hj Y q h _ hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7
    have hjLen : j < E'.length := hIndexLt7
    exact BoundaryStepCompatibility.boundary_step_smooth_pullback hres hSmoothEtale.totoStepData hSmoothEtale.baseChange
      hSmoothEtale.morphismInstances n L j (hSmoothEtale.step_invariance L j)
      (boundary_step_of_tower_compat hres hSmoothEtale.totoStepData hSmoothEtale.baseChange
        hSmoothEtale.schemeFacts n L O hL j)
      hBoundaryStep T hV hdim hO hDiffPower2 hj Y q h hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hjLen
  · intro T hV hdim hO hDiffPower2 hj Y q h _ _ hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hIndexLt7
    have hjLen : j < E'.length := hIndexLt7
    exact BoundaryStepCompatibility.boundary_step_sequence_pullback hres hSmoothEtale.totoStepData hSmoothEtale.baseChange
      hSmoothEtale.morphismInstances n L j
      (step_base_change_of_tower_compat hres hSmoothEtale.totoStepData hSmoothEtale.baseChange n L O hL j)
      hBoundaryStep T hV hdim hO hDiffPower2 hj Y q h hq E' hBoundaryEquiv hTakeEq2 hV' hDimLe15 hOrderBound11 hDerivRatioTwo hjLen
  · intro T hV hdim hO hDiffPower2 hj hcs
    exact stepAlgorithm_length_zero_of_empty_locus hres n L j T hV hdim hO hDiffPower2 hj hcs

theorem boundary_index_shift_compatibility
    (hres : BlowupRestrictionProperty.{u})
    (hSmoothEtale : BoundaryStepCompatibility.BoundaryStepHypotheses hres) :
    ∀ (n : ℕ) (L O : ResolutionAlgorithm.{u}),
      TowerCompatibility (fun d => d < n) L O →
      BoundaryIndexShiftCompatibility (fun d => d ≤ n) fun j => (resolutionComponents hres).stepAlgorithm L j :=
  fun n L O hL =>
    boundary_step_index_shift hres hSmoothEtale.totoStepData hSmoothEtale.baseChange hSmoothEtale.identity_blowup_compatibility
      n L O hL (hSmoothEtale.step_condition_of_nonempty_order_locus n L O hL)

end SchemeGeometry

end
