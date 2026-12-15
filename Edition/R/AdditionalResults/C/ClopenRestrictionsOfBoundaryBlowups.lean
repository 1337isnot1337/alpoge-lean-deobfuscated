/- Reading edition
Tracks open subsets through boundary blowups and proves that suitable clopen restrictions
yield closed immersions whose kernels transform strictly and whose restricted centers
recover the ambient centers.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothPullbackOfNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.StrictTransformsAndClopenRestrictions
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

variable (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)

def stageOpen (U₀ : (s.toBlowupSequence2.obj2 0).Opens) :
    (t : ℕ) → (s.toBlowupSequence2.obj2 t).Opens
  | 0 => U₀
  | t + 1 => s.toBlowupSequence2.stepMap2 t ⁻¹ᵁ stageOpen U₀ t

@[simp]
theorem stageOpen_zero (U₀ : (s.toBlowupSequence2.obj2 0).Opens) :
    stageOpen T j hj I₀ E₀ s U₀ 0 = U₀ := rfl

theorem stageOpen_succ (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) :
    stageOpen T j hj I₀ E₀ s U₀ (t + 1) =
      s.toBlowupSequence2.stepMap2 t ⁻¹ᵁ stageOpen T j hj I₀ E₀ s U₀ t := rfl

def restrictedStepMap (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) :
    (↑(stageOpen T j hj I₀ E₀ s U₀ (t + 1)) : Scheme.{u}) ⟶
      (↑(stageOpen T j hj I₀ E₀ s U₀ t) : Scheme.{u}) :=
  s.toBlowupSequence2.stepMap2 t ∣_ stageOpen T j hj I₀ E₀ s U₀ t

theorem restrictedStepMap_comp_inclusion (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) :
    restrictedStepMap T j hj I₀ E₀ s U₀ t ≫ (stageOpen T j hj I₀ E₀ s U₀ t).ι =
      (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSequence2.stepMap2 t :=
  AlgebraicGeometry.morphismRestrict_ι (s.toBlowupSequence2.stepMap2 t)
    (stageOpen T j hj I₀ E₀ s U₀ t)

theorem isClosed_stageOpen (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))) (t : ℕ) :
    IsClosed ((stageOpen T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence2.obj2 t))) := by
  induction t with
  | zero => exact hU
  | succ n ih =>
      have hV : IsOpen ((stageOpen T j hj I₀ E₀ s U₀ n : Set ↥(s.toBlowupSequence2.obj2 n))ᶜ) :=
        ih.isOpen_compl
      have h2 : IsOpen
          (((s.toBlowupSequence2.stepMap2 n ⁻¹ᵁ
              (⟨(stageOpen T j hj I₀ E₀ s U₀ n : Set ↥(s.toBlowupSequence2.obj2 n))ᶜ, hV⟩ :
                (s.toBlowupSequence2.obj2 n).Opens)) : (s.toBlowupSequence2.obj2 (n + 1)).Opens) :
            Set ↥(s.toBlowupSequence2.obj2 (n + 1))) :=
        TopologicalSpace.Opens.isOpen _
      have hPieceOpen : IsOpen ((stageOpen T j hj I₀ E₀ s U₀ (n + 1) :
          Set ↥(s.toBlowupSequence2.obj2 (n + 1)))ᶜ) := h2
      exact isOpen_compl_iff.mp hPieceOpen

theorem smooth_restricted_stage (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (t : ℕ) (ht : t ≤ s.toBlowupSequence2.length) :
    AlgebraicGeometry.Smooth ((stageOpen T j hj I₀ E₀ s U₀ t).ι ≫ s.stageStructureMap t) := by
  have : AlgebraicGeometry.Smooth (s.stageStructureMap t) :=
    MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hV s t ht
  infer_instance

theorem restricted_center_subset_orderLocus (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (_hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (t : ℕ) (ht : t < s.toBlowupSequence2.length) :
    (((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι).support : Set _) ⊆
      orderLocus ((s.ideal t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) T.mult := by
  intro y hy
  have hy0 : y ∈ ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι).support := hy
  have hy1 : (stageOpen T j hj I₀ E₀ s U₀ t).ι.base y ∈ (s.toBlowupSequence2.center t).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy0
    exact hy0
  have hy2 : (stageOpen T j hj I₀ E₀ s U₀ t).ι.base y ∈
      ((s.toBlowupSequence2.center t).support : Set ↥(s.toBlowupSequence2.obj2 t)) := hy1
  have hc : (stageOpen T j hj I₀ E₀ s U₀ t).ι.base y ∈ orderLocus (s.ideal t) T.mult :=
    s.stepValid t ht hy2
  have hMultLeOrder : (T.mult : ℕ∞) ≤
      orderAt (s.ideal t) ((stageOpen T j hj I₀ E₀ s U₀ t).ι.base y) :=
    (mem_order_locus_iff _ _ _).1 hc
  refine (mem_order_locus_iff _ _ _).2 ?_
  rw [order_at_comap_open_immersion]
  exact hMultLeOrder

theorem restricted_center_normal_crossings (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (t : ℕ) (ht : t < s.toBlowupSequence2.length) :
    CenterHasNormalCrossings ((stageOpen T j hj I₀ E₀ s U₀ t).ι ≫ s.stageStructureMap t)
      ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) := by
  have : AlgebraicGeometry.Smooth (s.stageStructureMap t) :=
    MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hV s t (le_of_lt ht)
  have hStageSnc : CenterHasNormalCrossings (s.stageStructureMap t) (s.toBlowupSequence2.center t) (s.boundary t) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact s.component_union_has_normal_crossings t ht
  exact center_normal_crossings_smooth_comap (s.stageStructureMap t) (stageOpen T j hj I₀ E₀ s U₀ t).ι
    (s.toBlowupSequence2.center t) (s.boundary t) hStageSnc

theorem restricted_boundary_step (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (t : ℕ) (ht : t < s.toBlowupSequence2.length) :
    List.map (fun D => D.comap (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι) (s.boundary (t + 1)) =
      List.map
          (strictTransformIdeal (restrictedStepMap T j hj I₀ E₀ s U₀ t)
            ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι))
          (List.map (fun D => D.comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) ++
        [exceptionalIdeal (restrictedStepMap T j hj I₀ E₀ s U₀ t)
            ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)] := by
  have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 (t + 1)) :=
    MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s (t + 1) ht
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSequence2.obj2 (t + 1)) := inferInstance
  have hex : (exceptionalIdeal (s.toBlowupSequence2.stepMap2 t) (s.toBlowupSequence2.center t)).comap
        (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι =
      exceptionalIdeal (restrictedStepMap T j hj I₀ E₀ s U₀ t)
        ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) :=
    restrict_exceptional_eq_coord_ideal (s.toBlowupSequence2.stepMap2 t) (s.toBlowupSequence2.center t)
      (stageOpen T j hj I₀ E₀ s U₀ t)
  have hst : ∀ D : (s.toBlowupSequence2.obj2 t).IdealSheafData,
      (strictTransformIdeal (s.toBlowupSequence2.stepMap2 t) (s.toBlowupSequence2.center t) D).comap
          (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι =
        strictTransformIdeal (restrictedStepMap T j hj I₀ E₀ s U₀ t)
          ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
          (D.comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) := fun D =>
    restrict_strict_transform_ideal (s.toBlowupSequence2.stepMap2 t) (s.toBlowupSequence2.center t) D
      (stageOpen T j hj I₀ E₀ s U₀ t)
  rw [s.boundaryStep t ht]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hex]
  congr 1
  exact List.map_congr_left fun D _ => hst D

section BasicOpenAux

variable (hres : BlowupRestrictionProperty.{u}) (hno : BlowupPreservesNoetherian.{u})

def restrictedStageEmbedding [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) :
    (↑(stageOpen T j hj I₀ E₀ s U₀ t) : Scheme.{u}) ⟶ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t :=
  (stageOpen T j hj I₀ E₀ s U₀ t).ι ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t

theorem restrictedStageEmbedding_eq [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) :
    restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t =
      (stageOpen T j hj I₀ E₀ s U₀ t).ι ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t := rfl

theorem isClosedImmersion_restrictedEmbedding [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))) (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) := by
  have hι : AlgebraicGeometry.IsClosedImmersion (stageOpen T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.isClosedImmersion_of_closed (stageOpen T j hj I₀ E₀ s U₀ t)
      (isClosed_stageOpen T j hj I₀ E₀ s U₀ hU t)
  have hClosedImm : AlgebraicGeometry.IsClosedImmersion (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) :=
    boundary_stage_map_closed_immersion hres hno T j hj I₀ E₀ s hpr t
  rw [restrictedStageEmbedding_eq]
  exact @IsClosedImmersion.comp _ _ _ _ _ hι hClosedImm

theorem restrictedEmbedding_comp_stepMap [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) :
    restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t =
      restrictedStepMap T j hj I₀ E₀ s U₀ t ≫ restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := boundaryStageMap_succ_comp_map hres hno T j hj I₀ E₀ s hpr t
  have h2 := restrictedStepMap_comp_inclusion T j hj I₀ E₀ s U₀ t
  have e1 : restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t =
      (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [restrictedStageEmbedding_eq]
    exact Category.assoc _ _ _
  have e2 : (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) =
      (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toBlowupSequence2.stepMap2 t ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have hStepComm2 : (stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toBlowupSequence2.stepMap2 t ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) =
      ((stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSequence2.stepMap2 t) ≫
        boundaryStageMap hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have hStepComm : ((stageOpen T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toBlowupSequence2.stepMap2 t) ≫
        boundaryStageMap hres hno T j hj I₀ E₀ s hpr t =
      (restrictedStepMap T j hj I₀ E₀ s U₀ t ≫ (stageOpen T j hj I₀ E₀ s U₀ t).ι) ≫
        boundaryStageMap hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have hCompEq : (restrictedStepMap T j hj I₀ E₀ s U₀ t ≫ (stageOpen T j hj I₀ E₀ s U₀ t).ι) ≫
        boundaryStageMap hres hno T j hj I₀ E₀ s hpr t =
      restrictedStepMap T j hj I₀ E₀ s U₀ t ≫ restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [restrictedStageEmbedding_eq]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (hStepComm2.trans (hStepComm.trans hCompEq)))

theorem restrictedEmbedding_comp_structureMap [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) :
    restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t =
      (stageOpen T j hj I₀ E₀ s U₀ t).ι ≫ s.stageStructureMap t := by
  have h1 : boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t =
      s.toBlowupSequence2.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀ :=
    boundary_stage_map_comp_proj hres hno T j hj I₀ E₀ s hpr t
  have h2 : (s.toBlowupSequence2.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀) ≫ T.structureMap2 = s.stageStructureMap t :=
    (Category.assoc (s.toBlowupSequence2.structureMap2 t) (boundarySubschemeInclusion T j hj I₀ E₀) T.structureMap2).trans
      (MarkedBlowupSequence.stageStructureMap_eq s t).symm
  have h3 : (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structureMap2 = s.stageStructureMap t := by
    rw [h1]
    exact h2
  have key : boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
      liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t = s.stageStructureMap t :=
    (Category.assoc (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) T.structureMap2).symm.trans h3
  have e1 : restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t =
      (stageOpen T j hj I₀ E₀ s U₀ t).ι ≫
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
          liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) := by
    rw [restrictedStageEmbedding_eq]
    exact Category.assoc _ _ _
  exact e1.trans (congrArg (fun g => (stageOpen T j hj I₀ E₀ s U₀ t).ι ≫ g) key)

theorem restrictedEmbedding_ker_succ [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))) (t : ℕ)
    (ht : t < s.toBlowupSequence2.length) :
    Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)) := by
  have hlen : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length = s.toBlowupSequence2.length := by
    rw [MarkedBlowupSequenceData.ofMarkedSequence_toBlowupSequenceData, BlowupSequenceData.ofBlowupSequence_length]
  have htLt : t < (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length := by
    rw [hlen]; exact ht
  have hSuccLe : t + 1 ≤ (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length := htLt
  have : AlgebraicGeometry.IsNoetherian
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    pushforward_stage_is_noetherian (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr (t + 1) hSuccLe
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have hKerEq : Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      strictTransformIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)) :=
    pushforward_stage_embedding_ker_succ (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t htLt
  have h := ker_clopen_eq_strict_transform
      (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)
      (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1))
      (s.toBlowupSequence2.stepMap2 t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
      (boundaryStageMap_succ_comp_map hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (stageOpen T j hj I₀ E₀ s U₀ t) (isClosed_stageOpen T j hj I₀ E₀ s U₀ hU t) hKerEq
  rw [restrictedStageEmbedding_eq, restrictedStageEmbedding_eq, stageOpen_succ]
  exact h

private theorem ideal_support_subset_stageOpen (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0))) :
    ∀ t : ℕ, t ≤ s.toBlowupSequence2.length →
      (((s.ideal t).support : Set ↥(s.toBlowupSequence2.obj2 t))) ⊆
        ((stageOpen T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence2.obj2 t))) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact hsupp
  | succ n ih =>
      intro hn
      have hn' : n < s.toBlowupSequence2.length := hn
      have h1 := s.support_succ_subset_preimage n hn'
      have h2 := ih (le_of_lt hn')
      intro x hx
      have hx1 : (s.toBlowupSequence2.stepMap2 n).base x ∈
          (((s.ideal n).support : Set ↥(s.toBlowupSequence2.obj2 n))) := h1 hx
      exact h2 hx1

private theorem center_support_subset_stageOpen (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (t : ℕ) (ht : t < s.toBlowupSequence2.length) :
    (((s.toBlowupSequence2.center t).support : Set ↥(s.toBlowupSequence2.obj2 t))) ⊆
      ((stageOpen T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence2.obj2 t))) := by
  intro x hx
  have h1 : x ∈ orderLocus (s.ideal t) T.mult := s.stepValid t ht hx
  have h2 : x ∈ orderLocus (s.ideal t) 1 :=
    order_locus_antitone_threshold (s.ideal t) hm h1
  have h3 : x ∈ (s.ideal t).support := (mem_order_locus_one_iff _ _).1 h2
  have h4 : x ∈ (((s.ideal t).support : Set ↥(s.toBlowupSequence2.obj2 t))) := h3
  exact ideal_support_subset_stageOpen T j hj I₀ E₀ s U₀ hsupp t (le_of_lt ht) h4

private theorem pushforwardIdeal_comp_of_eq {S X P : Scheme.{u}} (ι : S ⟶ X) (emb : X ⟶ P)
    (J : S.IdealSheafData) (Z : X.IdealSheafData) (hIndexJ : pushforwardIdeal ι J = Z) :
    pushforwardIdeal (ι ≫ emb) J = pushforwardIdeal emb Z := by
  subst hIndexJ
  exact Scheme.IdealSheafData.map_comp J ι emb

theorem ambient_center_eq_restricted_pushforward [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (t : ℕ) (ht : t < s.toBlowupSequence2.length) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t =
      pushforwardIdeal (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) := by
  have hPieceClosed : IsClosed ((stageOpen T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence2.obj2 t))) :=
    isClosed_stageOpen T j hj I₀ E₀ s U₀ hU t
  have : AlgebraicGeometry.IsClosedImmersion (stageOpen T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.isClosedImmersion_of_closed _ hPieceClosed
  have hsub : (((s.toBlowupSequence2.center t).support : Set ↥(s.toBlowupSequence2.obj2 t))) ⊆
      ((stageOpen T j hj I₀ E₀ s U₀ t : Set ↥(s.toBlowupSequence2.obj2 t))) :=
    center_support_subset_stageOpen T j hj I₀ E₀ s U₀ hm hsupp t ht
  have h1 : pushforwardIdeal (stageOpen T j hj I₀ E₀ s U₀ t).ι
        ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
      = s.toBlowupSequence2.center t :=
    pushforward_comap_eq_of_clopen_support (s.toBlowupSequence2.center t)
      (stageOpen T j hj I₀ E₀ s U₀ t) hPieceClosed hsub
  rw [lift_boundary_center_eq_pushforward, restrictedStageEmbedding_eq]
  exact (pushforwardIdeal_comp_of_eq (stageOpen T j hj I₀ E₀ s U₀ t).ι
    (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)
    ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
    (s.toBlowupSequence2.center t) h1).symm

end BasicOpenAux

end BoundaryStepCompatibility

end SchemeGeometry

end
