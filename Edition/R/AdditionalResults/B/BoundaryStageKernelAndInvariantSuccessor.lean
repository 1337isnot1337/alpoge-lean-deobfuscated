/- Reading edition
Identifies the next boundary stage kernel with the strict transform of the preceding
kernel and propagates the boundary compatibility invariant through one blowup.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.StrictTransformRestrictionToSubschemes
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.R.RelativeDerivativeSumsUnderBlowup
import R.AdditionalResults.B.BoundaryStageInvariantForLiftedResolution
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

theorem lifted_boundary_proj_succ (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t := by
  show (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj (t + 1) ≫ T.structureMap2 =
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2)
  rw [BlowupSequenceData.proj_succ, Category.assoc]

theorem boundary_stage_ker_succ (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)) :=
  pushforward_stage_embedding_ker_succ (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t ht

namespace BoundaryStageInvariant

private theorem range_finite_aux.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (M : List β) (L : List α) (i : ℕ) (hi : i < L.length)
    (h : i < (L.map f ++ M).length) :
    (L.map f ++ M)[i]'h = f (L[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem succ3 {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents} {t : ℕ}
    (hStageInvariant2 : BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr t)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (ht : t < s.length) :
    BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    lift_boundary_resolution_length hres hno T j hj I₀ E₀ s hpr
  have hMapProp : isBlowup ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t) :=
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).stepSpec t (by rw [hlen]; exact ht)
  have hNoetherianNext : AlgebraicGeometry.IsNoetherian
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    liftBoundary_obj_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have noethSucc : TopologicalSpace.NoetherianSpace
      ↥((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have locNoethA : AlgebraicGeometry.IsLocallyNoetherian
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have hNoetherianSucc : AlgebraicGeometry.IsNoetherian
      ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.obj (t + 1)) :=
    MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s (t + 1) (by omega)
  have locNoethB : AlgebraicGeometry.IsLocallyNoetherian
      ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.obj (t + 1)) := inferInstance
  have hLiftedSmooth : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    hStageInvariant2.smooth_structureMap
  have hStageStrProp2 : CenterHasNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) :=
    hStageInvariant2.center_normalCrossings_boundary hlift ht
  have hStageStrProp : CenterHasNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ::
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) :=
    hStageInvariant2.center_normalCrossings_with_kernel hlift ht
  have hKerLe : Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ≤
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t :=
    boundaryStageMap_ker_le_center hres hno T j hj I₀ E₀ s hpr t
  have hKerEq : Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)) :=
    boundary_stage_ker_succ hres hno T j hj I₀ E₀ s hpr t ht
  have hps : liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t :=
    lifted_boundary_proj_succ hres hno T j hj I₀ E₀ s hpr t
  have hSmoothMapComp : AlgebraicGeometry.Smooth
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_blowup_of_normal_crossings hStageStrProp2 hMapProp
  have hSmoothSucc : AlgebraicGeometry.Smooth
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact hSmoothMapComp
  have hGoodSucc : IsSimpleNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1)) := by
    rw [hps, BlowupSequenceData.boundaryList_succ]
    exact simple_normal_crossings_blowup
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) hMapProp hStageInvariant2.boundaryCondition hStageStrProp2
  have hjLtLen : j < ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).length := hStageInvariant2.hIdx9
  have hidx : j < ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1)).length := by
    have h1 : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).length = E₀.length + t :=
      BlowupSequenceData.boundaryList_length _ _ _
    have h2 : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1)).length
        = E₀.length + (t + 1) := BlowupSequenceData.boundaryList_length _ _ _
    omega
  have hjLtLen2 : j < (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).map
      (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact hjLtLen
  have hj2 : j < ((((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).map
        (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have hBoundarySuccAtJ : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hKerEq, ← hStageInvariant2.boundaryEntryEq]
    refine (List.getElem_of_eq
      (BlowupSequenceData.boundaryList_succ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact range_finite_aux
      (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t))
      [exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)]
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) j hjLtLen hj2
  have hCenterComap : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).comap
      (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [lift_boundary_center_eq_pushforward hres hno T j hj I₀ E₀ s hpr t]
    exact comap_map_of_closed_immersion
      (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1)).eraseIdx j =
      List.map (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t))
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) ++
        [exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [BlowupSequenceData.boundaryList_succ, List.eraseIdx_append_of_lt_length hjLtLen2, List.eraseIdx_map]
  have hB := new_boundary_comap_closed_immersion
    (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
    (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)
    (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.stepMap2 t)
    (boundaryStageMap_succ_comp_map hres hno T j hj I₀ E₀ s hpr t) hKerEq
    (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) hStageStrProp hKerLe hMapProp
  have hMapComap : List.map
      (fun D => D.comap (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, hStageInvariant2.boundaryMapEq, hCenterComap]
    exact (s.boundaryStep t ht).symm
  have hMultLe : ∀ l, l ≤ T.mult →
      controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => hStageInvariant2.controlledIteratedDerivIdeal_le_center_pow hPowerBound22 hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    BlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr)
      (iteratedDerivIdealSheaf T.base T.structureMap2 l I₀) (T.mult - l) t
      (hStageInvariant2.controlledDeriv_exceptional_factor hPowerBound22 hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, hMapComap, hGoodSucc, hBoundarySuccAtJ, hSmoothSucc⟩
  · intro l hl i hi
    by_cases hiLt6 : i < t
    · exact hStageInvariant2.existsStepIdeal l hl i hiLt6
    · have hiEqT : i = t := by omega
      rw [hiEqT]
      exact hStageInvariant2.controlledDeriv_exceptional_factor       hPowerBound22 hm hV hlift ht l hl
  · intro hSmoothSucc2 hLftSucc n hn
    have hSmoothStage : AlgebraicGeometry.Smooth
        (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1)) := hSmoothSucc2
    have hLftStage : AlgebraicGeometry.LocallyOfFiniteType
        (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1)) := hLftSucc
    have hest : ∀ m, m < T.mult →
        iteratedDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) m
            (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, iteratedRelativeDerivIdealSheaf T.base
            (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [controlledIteratedDerivIdeal_zero_order]
      exact hStageInvariant2.derivBound3 m hm'
    have key := relative_deriv_bound_after_blowup
      T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t))
      (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j)
      hStageStrProp hKerLe hMapProp T.mult
      (fun l => controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hMultLe hest
      (fun l => controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : iteratedDerivIdealSheaf T.base
          (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult (t + 1)) =
        iteratedDerivIdealSheaf T.base
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
            liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) n
          (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [controlledIteratedDerivIdeal_zero_order]
      exact iteratedDerivIdealSheaf_congr
        (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
          liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, iteratedRelativeDerivIdealSheaf T.base
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
            liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
          (strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, iteratedRelativeDerivIdealSheaf T.base
          (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [hKerEq]
      exact iSup_congr fun l => iSup_congr fun _ =>
        iteratedRelativeDerivIdealSheaf_congr
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t ≫
            liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
          (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))

end BoundaryStageInvariant

end BoundaryStepCompatibility

end SchemeGeometry

end
