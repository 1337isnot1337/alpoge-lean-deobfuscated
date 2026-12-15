/- Reading edition
Shows that the boundary compatibility invariant relative to an initial open subset
persists through the next blowup under the stated support and ideal power hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.StrictTransformRestrictionToSubschemes
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.O.OpenBoundaryStageCompatibility
import R.AdditionalResults.R.RelativeDerivativeSumsUnderBlowup
import R.AdditionalResults.B.BoundaryStageInvariantForLiftedResolution
import R.AdditionalResults.B.BoundaryStageKernelAndInvariantSuccessor
import R.AdditionalResults.C.ClopenRestrictionsOfBoundaryBlowups
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.P.PrincipalizationStageNormalCrossings
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

namespace OpenBoundaryStageInvariant

private theorem get_of_eq_map_append {α β : Type*} (f : α → β) (L : List α) (suffix2 : List β)
    (L' : List β) (hL : L' = L.map f ++ suffix2) (i : ℕ) (hi : i < L.length) (hi' : i < L'.length) :
    L'[i]'hi' = f (L[i]'hi) := by
  subst hL
  have h1 : i < (L.map f).length := by simpa using hi
  rw [List.getElem_append_left h1, List.getElem_map]

theorem succ3 {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (ht : t < s.length) :
    OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ (t + 1) := by
  have hLiftedSmooth : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structureMap
  have hNoetherianObj : AlgebraicGeometry.IsNoetherian ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t) :=
    liftBoundary_obj_noetherian hres hno T j hj I₀ E₀ s hpr t (by omega)
  have hNoetherianNext : AlgebraicGeometry.IsNoetherian ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    liftBoundary_obj_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have hNoetherianSucc : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 (t + 1)) :=
    MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s (t + 1) (by omega)
  have hNoetherianModel : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 t) :=
    MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s t (by omega)
  have hci : AlgebraicGeometry.IsClosedImmersion
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    isClosedImmersion_restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have hClosedImmersion : AlgebraicGeometry.IsClosedImmersion
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) :=
    isClosedImmersion_restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ hU (t + 1)
  have htd : t < (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length := by
    rw [lift_boundary_resolution_length]; exact ht
  have hπ := (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).stepSpec t htd
  have hLift := restricted_stage_ker_le_lifted_center hres hno T j hj I₀ E₀ s hpr U₀ hU hm hsupp t ht
  have hInvLift := hinv.center_normalCrossings_with_kernel hlift hm hV hU hsupp ht
  have hInvStep := hinv.center_normalCrossings_boundary hlift hm hV hU hsupp ht
  have hSmoothMapComp : AlgebraicGeometry.Smooth
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_blowup_of_normal_crossings hInvLift hπ
  have hps : liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t :=
    lifted_boundary_proj_succ hres hno T j hj I₀ E₀ s hpr t
  have hKerSucc : Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)) :=
    restrictedEmbedding_ker_succ T j hj I₀ E₀ s hres hno hpr U₀ hU t ht
  have hidx : j < ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1)).length := by
    have h := hinv.hIdx9
    rw [BlowupSequenceData.boundaryList_length] at h ⊢
    omega
  refine ⟨?_, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact hinv.existsStepIdeal l hl i h
    · subst h
      exact hinv.controlledDeriv_exceptional_factor hPowerBound22 hm hV hlift hU hsupp ht l hl
  · intro hHyp n hn
    have hest : ∀ m, m < T.mult →
        iteratedDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) m
            (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l, ⨆ _ : l ≤ m, iteratedRelativeDerivIdealSheaf T.base
            (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)) (m - l)
            (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hmLtMult
      rw [controlledIteratedDerivIdeal_zero_order]
      exact hinv.derivBound3 m hmLtMult
    have hK : ∀ l, l ≤ T.mult →
        controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := fun l hl =>
      hinv.controlledIteratedDerivIdeal_le_center_pow hPowerBound22 hm hV hlift hU hsupp ht l hl
    have hK' : ∀ l, l ≤ T.mult →
        exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
              ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
            controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1) =
          (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) := by
      intro l hl
      exact BlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ _ _ _ _
        (hinv.controlledDeriv_exceptional_factor hPowerBound22 hm hV hlift hU hsupp ht l hl)
    have hqc : AlgebraicGeometry.QuasiCompact
        (offCenterInclusion ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
          (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))) :=
      SchemeGeometry.quasi_compact_off_center_inclusion _ _ _
    have key := relative_deriv_bound_after_blowup
      T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) hInvLift hLift hπ T.mult
      (fun l => controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hK hest
      (fun l => controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have e1 : iteratedDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult (t + 1)) =
        iteratedDerivIdealSheaf T.base
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
            liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult (t + 1)) :=
      iteratedDerivIdealSheaf_congr _ _ hps _ _
    have e2 : ∀ l : ℕ,
        iteratedRelativeDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1))
            (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))) (n - l)
            (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) =
          iteratedRelativeDerivIdealSheaf T.base
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
              liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
            (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
              ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
              (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))) (n - l)
            (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      intro l
      rw [hKerSucc]
      exact iteratedRelativeDerivIdealSheaf_congr _ _ hps _ _ _
    rw [e1]
    simp only [e2]
    have h0 : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult (t + 1) =
        controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 (t + 1) :=
      (controlledIteratedDerivIdeal_zero_order hres hno T j hj I₀ E₀ s hpr (t + 1)).symm
    rw [h0]
    exact key
  · have hbs := BlowupSequenceData.boundaryList_succ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr) E₀ t
    have hlen : j < (List.map (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t))
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)).length := by
      simpa using hinv.hIdx9
    have hCenterComap : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).comap
        (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) =
        (s.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι := by
      rw [ambient_center_eq_restricted_pushforward T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht]
      exact comap_map_of_closed_immersion _ _
    rw [hbs, List.eraseIdx_append_of_lt_length hlen _, List.eraseIdx_map,
      new_boundary_comap_closed_immersion (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)
        (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))
        (restrictedStepMap T j hj I₀ E₀ s U₀ t)
        (restrictedEmbedding_comp_stepMap T j hj I₀ E₀ s hres hno hpr U₀ t) hKerSucc
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) hInvLift hLift hπ,
      restricted_boundary_step T j hj I₀ E₀ s U₀ hV t ht, hCenterComap]
    refine drop_trivial_map_append_congr _ ?_ _ _ _ hinv.boundaryMapEq
    exact SchemeGeometry.strict_transform_ideal_top _ _
  · rw [hps, BlowupSequenceData.boundaryList_succ]
    exact simple_normal_crossings_blowup _ _ _ _ hπ hinv.boundaryCondition hInvStep
  · rw [hKerSucc, ← hinv.boundaryEntryEq]
    exact get_of_eq_map_append
      (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t))
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)
      [exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)]
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1))
      (BlowupSequenceData.boundaryList_succ _ E₀ t) j hinv.hIdx9 hidx
  · rw [hps]
    exact hSmoothMapComp

end OpenBoundaryStageInvariant

end BoundaryStepCompatibility

end SchemeGeometry

end
