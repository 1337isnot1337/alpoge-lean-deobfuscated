/- Reading edition
Establishes base cases and inductive properties of an invariant for resolutions lifted
from a boundary divisor, including Noetherianity, controlled derivative ideal bounds,
exceptional factorizations and normal crossings of centers.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.StrictTransformRestrictionToSubschemes
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.C.ControlledIdealPowerComparison
import R.AdditionalResults.R.RestrictedOrderLocusLifting
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps
import R.AdditionalResults.M.MovingBoundaryEntriesToTheFront
import R.AdditionalResults.B.BlowupSequencePushforwardIsomorphisms
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.P.PrincipalizationStageNormalCrossings
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def CenterLiftsNormalCrossings : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (H : P.IdealSheafData) (N : List P.IdealSheafData),
    IsSimpleNormalCrossings p (H :: N) →
    ∀ Z : H.subscheme.IdealSheafData,
      CenterHasNormalCrossings (H.subschemeι ≫ p) Z (N.map (fun D => D.comap H.subschemeι)) →
      CenterHasNormalCrossings p (pushforwardIdeal H.subschemeι Z) (H :: N)

theorem iteratedDerivIdealSheaf_congr {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (r : ℕ) (J : Y.IdealSheafData) :
    iteratedDerivIdealSheaf k p r J = iteratedDerivIdealSheaf k q r J := by
  subst h
  rfl

theorem iteratedRelativeDerivIdealSheaf_congr {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (P : Y.IdealSheafData) (r : ℕ) (J : Y.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P r J = iteratedRelativeDerivIdealSheaf k q P r J := by
  subst h
  rfl

theorem pushforwardIdeal_iso {A B : Scheme.{u}} (e : A ≅ B) (J : A.IdealSheafData) :
    pushforwardIdeal e.hom J = J.comap e.inv := by
  rw [SchemeGeometry.pushforward_ideal_eq_comap_inv e.hom J,
    CategoryTheory.IsIso.Iso.inv_hom]

namespace BoundaryStepCompatibility

theorem liftedStageStructureMap_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr 0 = T.structureMap2 := by
  have h0 : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.structureMap2 = T.structureMap2 := by
    rw [BlowupSequenceData.proj_zero3]
    exact Category.id_comp T.structureMap2
  exact h0

private theorem map_comap_id2 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap (CategoryTheory.CategoryStruct.id X)) E = E := by
  simp

theorem liftBoundary_boundaryList_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ 0 = E₀ := by
  rw [BlowupSequenceData.boundaryList_zero]
  show List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (CategoryTheory.CategoryStruct.id T.scheme)) E₀ = E₀
  exact map_comap_id2 E₀

theorem boundaryStageMap_ker_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0) = T.boundary.get ⟨j, hj⟩ := by
  rw [boundaryStageMap_zero hres hno T j hj I₀ E₀ s hpr]
  exact (Scheme.Hom.ker_comp_of_isIso s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

private theorem liftBoundary_obj_noetherian_aux
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    t ≤ s.length →
      AlgebraicGeometry.IsNoetherian ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t) := by
  induction t with
  | zero =>
      intro _
      exact noetherian_of_iso (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.symm
  | succ n ih =>
      intro ht
      have hn : n < s.length := ht
      have : AlgebraicGeometry.IsNoetherian ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj n) :=
        ih (le_of_lt hn)
      have hlen : n < (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length := by
        rw [lift_boundary_resolution_length hres hno T j hj I₀ E₀ s hpr]
        exact hn
      exact noetherian_of_blowup ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).stepSpec n hlen)

theorem liftBoundary_obj_noetherian (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (t : ℕ) (ht : t ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t) :=
  liftBoundary_obj_noetherian_aux hres hno T j hj I₀ E₀ s hpr t ht

theorem boundaryStageMap_ker_le_center (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ≤
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t := by
  have key : Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ≤
      Scheme.Hom.ker ((s.center t).subschemeι ≫
        boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) := by
    apply Scheme.Hom.le_ker_comp
  have h2 := (pushforward_ideal_eq_ker2
    (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) (s.center t)).symm
  have h3 := (lift_boundary_center_eq_pushforward hres hno T j hj I₀ E₀ s hpr t).symm
  exact le_of_le_of_eq key (h2.trans h3)

theorem controlledIteratedDerivIdeal_zero_stage (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (l : ℕ) :
    controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l 0 =
      iteratedDerivIdealSheaf T.base T.structureMap2 l I₀ := by
  unfold controlledIteratedDerivIdeal
  rw [BlowupSequenceData.controlledIdeal_zero]
  show (iteratedDerivIdealSheaf T.base T.structureMap2 l I₀).comap
      (CategoryTheory.CategoryStruct.id T.scheme) =
    iteratedDerivIdealSheaf T.base T.structureMap2 l I₀
  simp

theorem controlledIteratedDerivIdeal_zero_order (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 t =
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t := by
  rfl

structure BoundaryStageInvariant (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) : Prop where
  existsStepIdeal : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
  hIdx9 : j < ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).length
  derivBound3 : ∀ [smoothInst : AlgebraicGeometry.Smooth
        (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)]
      [locallyFiniteTypeInst : AlgebraicGeometry.LocallyOfFiniteType
        (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      iteratedDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) ≤
        ⨆ l ≤ n, iteratedRelativeDerivIdealSheaf T.base
          (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)) (n - l)
          (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
  boundaryMapEq :
    List.map (fun D => D.comap (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t))
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) = s.boundary t
  boundaryCondition : IsSimpleNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)
  boundaryEntryEq : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)[j]'hIdx9 =
      Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)
  smooth_structureMap :
    AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)

namespace BoundaryStageInvariant

theorem exceptional_factor_of_invariant {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents} {t : ℕ}
    (hStageInvariant2 : BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr t) :
    ∀ i < t, ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hStageInvariant2.existsStepIdeal 0 (Nat.zero_le T.mult) i hi
  refine ⟨B, ?_⟩
  rw [← controlledIteratedDerivIdeal_zero_order hres hno T j hj I₀ E₀ s hpr i, ← hB, Nat.sub_zero]

theorem controlledIdeal_comap_boundaryStage {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents} {t : ℕ}
    (hStageInvariant2 : BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr t) (ht : t ≤ s.length) :
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  SchemeGeometry.BoundaryStepCompatibility.lifted_ideal_comap_boundary_stage_map hres hno T j hj I₀ E₀ s hpr t ht hStageInvariant2.exceptional_factor_of_invariant

private theorem smooth_of_eq2 {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

theorem center_support_subset_orderLocus2 {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents} {t : ℕ}
    (hStageInvariant2 : BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr t)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (ht : t < s.length) :
    (↑((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      orderLocus ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) T.mult := by
  have hLiftedSmooth : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    hStageInvariant2.smooth_structureMap
  have hLocallyFiniteType5 : AlgebraicGeometry.LocallyOfFiniteType
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) := inferInstance
  have hStepAux16 : boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t
      = (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structureMap2 :=
    (Category.assoc _ _ _).symm
  have hWeightLe : (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structureMap2
      = (s.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀) ≫ T.structureMap2 :=
    congrArg (fun f : (MarkedBlowupSequenceData.ofMarkedSequence s).obj t ⟶ T.scheme => f ≫ T.structureMap2)
      (boundary_stage_map_comp_proj hres hno T j hj I₀ E₀ s hpr t)
  have hCompSpec : (s.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀) ≫ T.structureMap2 = s.stageStructureMap t :=
    (Category.assoc _ _ _).trans (MarkedBlowupSequence.stageStructureMap_eq s t).symm
  have hcomp := hStepAux16.trans (hWeightLe.trans hCompSpec)
  have hCompSmooth : AlgebraicGeometry.Smooth (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
      liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_of_eq2 hcomp
      (MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hV s t (le_of_lt ht))
  have hdom := hStageInvariant2.derivBound3 (T.mult - 1) (by omega)
  have hPowLeAll : ∀ l < T.mult,
      controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact controlledIteratedDeriv_pow_le hres hno T j hj I₀ E₀ s hpr hPowerBound22 l hl t
      (le_of_lt ht) hStageInvariant2.exceptional_factor_of_invariant (fun i hi => hStageInvariant2.existsStepIdeal l (le_of_lt hl) i hi)
  intro x hx
  rw [lift_boundary_center_support hres hno T j hj I₀ E₀ s hpr t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ orderLocus (s.ideal t) T.mult := by
    have hSpec := s.stepValid t ht
    exact hSpec hy
  have hy2 : y ∈ orderLocus
      (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)) T.mult := by
    rw [hStageInvariant2.controlledIdeal_comap_boundaryStage (le_of_lt ht)]
    exact hy1
  exact orderLocus_of_restriction_deriv_bound T.base
    (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
    (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) T.mult hm
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t)
    (fun l => controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hdom hPowLeAll y hy2

private theorem closedImmersion_iso_kerSubscheme {S X : Scheme.{u}} (f : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : S ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f :=
  ⟨asIso f.toImage, f.toImage_imageι⟩

private theorem pushforwardIdeal_comp2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (J : A.IdealSheafData) :
    pushforwardIdeal g (pushforwardIdeal f J) = pushforwardIdeal (f ≫ g) J :=
  (Scheme.IdealSheafData.map_comp J f g).symm

private theorem normalCrossings_pushforward_closed {k : Type u} [Field k] [CharZero k]
    {P S : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ P) [AlgebraicGeometry.IsClosedImmersion ι]
    (q : S ⟶ Spec (CommRingCat.of k)) (hq : ι ≫ p = q)
    (centerIdeal6 : S.IdealSheafData) (restrictedBoundary : List S.IdealSheafData) (N : List P.IdealSheafData)
    (hN : List.map (fun D : P.IdealSheafData => D.comap ι) N = restrictedBoundary)
    (hNormalCrossings2 : IsSimpleNormalCrossings p (Scheme.Hom.ker ι :: N))
    (hNormalCrossings3 : CenterHasNormalCrossings q centerIdeal6 restrictedBoundary)
    (hlift : CenterLiftsNormalCrossings.{u}) :
    CenterHasNormalCrossings p (pushforwardIdeal ι centerIdeal6) (Scheme.Hom.ker ι :: N) := by
  obtain ⟨e, he⟩ := closedImmersion_iso_kerSubscheme ι
  have hinv : e.inv ≫ ι = (Scheme.Hom.ker ι).subschemeι := by
    have h := congrArg (fun m => e.inv ≫ m) he.symm
    simpa using h
  have hq' : e.inv ≫ q = (Scheme.Hom.ker ι).subschemeι ≫ p := by
    rw [← hq, ← Category.assoc, hinv]
  have hlist : List.map (fun D : S.IdealSheafData => D.comap e.inv) restrictedBoundary
      = List.map (fun D : P.IdealSheafData =>
          D.comap (Scheme.Hom.ker ι).subschemeι) N := by
    rw [← hN, List.map_map]
    refine List.map_congr_left ?_
    intro D _
    show (D.comap ι).comap e.inv = D.comap (Scheme.Hom.ker ι).subschemeι
    rw [← hinv]
    simp
  have hAux : CenterHasNormalCrossings ((Scheme.Hom.ker ι).subschemeι ≫ p) (centerIdeal6.comap e.inv)
      (List.map (fun D : P.IdealSheafData =>
        D.comap (Scheme.Hom.ker ι).subschemeι) N) := by
    have h := boundaryCompatibility_comap_iso q e.symm centerIdeal6 restrictedBoundary hNormalCrossings3
    simp only [Iso.symm_hom] at h
    rw [hq', hlist] at h
    exact h
  have hfin := hlift k P p (Scheme.Hom.ker ι) N hNormalCrossings2 (centerIdeal6.comap e.inv) hAux
  have hPushforward : pushforwardIdeal (Scheme.Hom.ker ι).subschemeι (centerIdeal6.comap e.inv)
      = pushforwardIdeal ι centerIdeal6 := by
    rw [← pushforwardIdeal_iso e centerIdeal6, pushforwardIdeal_comp2 e.hom _ centerIdeal6, he]
  rwa [hPushforward] at hfin

theorem center_normalCrossings_with_kernel {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents} {t : ℕ}
    (hStageInvariant2 : BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr t)
    (hlift : CenterLiftsNormalCrossings.{u}) (ht : t < s.length) :
    CenterHasNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ::
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) := by
  have hsmooth : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    hStageInvariant2.smooth_structureMap
  have hLiftedSnc : IsSimpleNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) ::
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) := by
    have h1 := simple_normal_crossings_move_to_front (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) j hStageInvariant2.hIdx9 hStageInvariant2.boundaryCondition
    rwa [move_to_front_eq_cons_erase_idx _ _ hStageInvariant2.hIdx9, hStageInvariant2.boundaryEntryEq] at h1
  have hStepAux16 : boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t
      = (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structureMap2 :=
    (Category.assoc _ _ _).symm
  have hWeightLe : (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
          (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.structureMap2
      = (s.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀) ≫ T.structureMap2 :=
    congrArg (fun f : (MarkedBlowupSequenceData.ofMarkedSequence s).obj t ⟶ T.scheme => f ≫ T.structureMap2)
      (boundary_stage_map_comp_proj hres hno T j hj I₀ E₀ s hpr t)
  have hCompSpec : (s.structureMap2 t ≫ boundarySubschemeInclusion T j hj I₀ E₀) ≫ T.structureMap2 = s.stageStructureMap t :=
    (Category.assoc _ _ _).trans (MarkedBlowupSequence.stageStructureMap_eq s t).symm
  have hq : boundaryStageMap hres hno T j hj I₀ E₀ s hpr t ≫
      liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t = s.stageStructureMap t :=
    hStepAux16.trans (hWeightLe.trans hCompSpec)
  have hNormalCrossings3 : CenterHasNormalCrossings (s.stageStructureMap t) (s.center t) (s.boundary t) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact s.component_union_has_normal_crossings t ht
  rw [lift_boundary_center_eq_pushforward hres hno T j hj I₀ E₀ s hpr t]
  exact normalCrossings_pushforward_closed (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
    (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) (s.stageStructureMap t) hq (s.center t)
    (s.boundary t) (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j)
    hStageInvariant2.boundaryMapEq hLiftedSnc hNormalCrossings3 hlift

theorem center_normalCrossings_boundary {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents} {t : ℕ}
    (hStageInvariant2 : BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr t)
    (hlift : CenterLiftsNormalCrossings.{u}) (ht : t < s.length) :
    CenterHasNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) := by
  have hcons := center_normalCrossings_with_kernel hStageInvariant2 hlift ht
  refine center_crossings_of_move_to_front (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) j hStageInvariant2.hIdx9 ?_
  rw [move_to_front_eq_cons_erase_idx _ j hStageInvariant2.hIdx9, hStageInvariant2.boundaryEntryEq]
  exact hcons

theorem controlledDeriv_exceptional_factor
    {hres : BlowupRestrictionProperty.{u}}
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
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) := by
  rcases hl.lt_or_eq with hlt | h
  · have hMapSmooth : AlgebraicGeometry.Smooth
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2) := hStageInvariant2.smooth_structureMap
    have hNoetherianNext : AlgebraicGeometry.IsNoetherian
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      liftBoundary_obj_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) ht
    have hPowLe68 := controlledIteratedDeriv_pow_le hres hno T j hj I₀ E₀ s hpr hPowerBound22 l hlt t
      (le_of_lt ht) hStageInvariant2.exceptional_factor_of_invariant (hStageInvariant2.existsStepIdeal l hl)
    have hcos := order_locus_subset_of_pow_le T.base
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.structureMap2)
      (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) l T.mult hlt hPowLe68
    have hTrans := (center_support_subset_orderLocus2 hStageInvariant2 hPowerBound22 hm hV ht).trans hcos
    have hlen : t < (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length := by
      rw [lift_boundary_resolution_length hres hno T j hj I₀ E₀ s hpr]
      exact ht
    exact BlowupSequenceData.controlledIdeal_exceptional_factorization (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr)
      T.structureMap2 (iteratedDerivIdealSheaf T.base T.structureMap2 l I₀) (T.mult - l) t hlen
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) (center_normalCrossings_boundary hStageInvariant2 hlift ht) hTrans
  · refine ⟨(controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    rw [h, Nat.sub_self, pow_zero, one_mul]

theorem controlledIteratedDerivIdeal_le_center_pow {hres : BlowupRestrictionProperty.{u}}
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
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  rcases hl.lt_or_eq with hlt | h
  · have hMapSmooth : AlgebraicGeometry.Smooth
        (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) := hStageInvariant2.smooth_structureMap
    have hPowLe68 := controlledIteratedDeriv_pow_le hres hno T j hj I₀ E₀ s hpr hPowerBound22 l hlt t
      (le_of_lt ht) hStageInvariant2.exceptional_factor_of_invariant (hStageInvariant2.existsStepIdeal l hl)
    have hcos := order_locus_subset_of_pow_le T.base
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) l T.mult hlt hPowLe68
    exact le_center_pow_of_order_locus (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) (center_normalCrossings_boundary hStageInvariant2 hlift ht)
      (T.mult - l) ((center_support_subset_orderLocus2 hStageInvariant2 hPowerBound22 hm hV ht).trans hcos)
  · rw [h, Nat.sub_self, pow_zero]
    exact le_top

end BoundaryStageInvariant

private theorem map_comap_comp2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap f)
        (List.map (fun D : C.IdealSheafData => D.comap g) L)
      = List.map (fun D : C.IdealSheafData => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro D _
  simp

theorem boundaryStageInvariant_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hSnc4 : IsSimpleNormalCrossings T.structureMap2 E₀) (hIndexLt7 : j < E₀.length)
    (hGetEq : E₀[j]'hIndexLt7 = T.boundary[j]'hj)
    (hTruncEq : (E₀.eraseIdx j).take (T.boundary.length - 1) = E₀.eraseIdx j) :
    BoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr 0 := by
  have hBoundaryZero : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ 0 = E₀ :=
    liftBoundary_boundaryList_zero hres hno T j hj I₀ E₀ s hpr
  have hStructZero : liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr 0 = T.structureMap2 :=
    liftedStageStructureMap_zero hres hno T j hj I₀ E₀ s hpr
  have : @AlgebraicGeometry.LocallyOfFiniteType
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj 0)
      (Spec (CommRingCat.of T.base)) T.structureMap2 :=
    ‹AlgebraicGeometry.LocallyOfFiniteType T.structureMap2›
  have hControlledZero : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult 0 = I₀ := by
    rw [BlowupSequenceData.controlledIdeal_zero]
    show I₀.comap (CategoryTheory.CategoryStruct.id T.scheme) = I₀
    simp
  have hBoundaryEq : (restrictedBoundaryProblem T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          ((E₀.eraseIdx j).take (T.boundary.length - 1)) := rfl
  have hNormalCrossings3 : (restrictedBoundaryProblem T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (E₀.eraseIdx j) :=
    hBoundaryEq.trans (congrArg (List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)) hTruncEq)
  have hMapEq : List.map (fun D : (restrictedBoundaryProblem T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom) (restrictedBoundaryProblem T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
        D.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) (E₀.eraseIdx j) :=
    (congrArg (List.map (fun D : (restrictedBoundaryProblem T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom)) hNormalCrossings3).trans
      (map_comap_comp2 s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι (E₀.eraseIdx j))
  refine
    { existsStepIdeal := ?_
      hIdx9 := by rw [hBoundaryZero]; exact hIndexLt7
      derivBound3 := ?_
      boundaryMapEq := ?_
      boundaryCondition := ?_
      boundaryEntryEq := ?_
      smooth_structureMap := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro _ _ n _
    have h1 : iteratedDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr 0) n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult 0)
        = iteratedDerivIdealSheaf T.base T.structureMap2 n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult 0) :=
      iteratedDerivIdealSheaf_congr _ _ hStructZero n _
    have h2 : iteratedDerivIdealSheaf T.base T.structureMap2 n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult 0)
        = iteratedDerivIdealSheaf T.base T.structureMap2 n I₀ := by
      rw [hControlledZero]
    have h3 : iteratedDerivIdealSheaf T.base T.structureMap2 n I₀
        = controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr n 0 :=
      (controlledIteratedDerivIdeal_zero_stage hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_iSup₂_of_le n le_rfl ?_
    rw [Nat.sub_self, iterated_relative_deriv_sheaf_zero]
    exact le_of_eq (h1.trans (h2.trans h3))
  · rw [hBoundaryZero, boundaryStageMap_zero hres hno T j hj I₀ E₀ s hpr,
      MarkedBlowupSequence.boundary_zero s]
    exact hMapEq.symm
  · rw [hBoundaryZero, hStructZero]
    exact hSnc4
  · rw [boundaryStageMap_ker_zero hres hno T j hj I₀ E₀ s hpr]
    simp only [hBoundaryZero]
    exact hGetEq
  · rw [hStructZero]
    exact ‹AlgebraicGeometry.Smooth T.structureMap2›

end BoundaryStepCompatibility

end SchemeGeometry

end
