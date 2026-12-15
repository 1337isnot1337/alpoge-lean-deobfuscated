/- Reading edition
Compares exceptional ideals across commuting squares and uses stage embeddings to recover
boundary ideals from controlled transforms whenever the required exceptional power
factorizations exist.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem comap_exceptionalIdeal_of_square
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) :
    (exceptionalIdeal p (Z.map i)).comap i' = exceptionalIdeal q Z := by
  rw [exceptional_ideal_eq_comap, exceptional_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_comp, comap_map_of_closed_immersion]

theorem comap_transform_of_factorizations
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) (hCartier2 : isEffectiveCartierIdeal (exceptionalIdeal q Z))
    (m : ℕ) (A : X.IdealSheafData) (A' : X'.IdealSheafData) (J' : S'.IdealSheafData)
    (hA : exceptionalIdeal p (Z.map i) ^ m * A' = A.comap p)
    (hIndexJ : exceptionalIdeal q Z ^ m * J' = (A.comap i).comap q) :
    A'.comap i' = J' := by
  have h1 : (exceptionalIdeal p (Z.map i) ^ m * A').comap i' = (A.comap p).comap i' := by
    rw [hA]
  rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
    comap_exceptionalIdeal_of_square i i' p q hsq Z,
    ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp] at h1
  have h2 : exceptionalIdeal q Z ^ m * A'.comap i' = exceptionalIdeal q Z ^ m * J' := by
    rw [h1, hIndexJ]
  exact (hCartier2.pow m).mul_left_cancel2 h2

namespace BoundaryStepCompatibility

variable (hres : BlowupRestrictionProperty.{u}) (hno : BlowupPreservesNoetherian.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)

theorem boundaryStageMap_succ_comp_map (t : ℕ) :
    boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t =
      s.stepMap2 t ≫ boundaryStageMap hres hno T j hj I₀ E₀ s hpr t :=
  pushforward_stage_embedding_commutes (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t

instance boundaryStageMapClosedImmersion (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) :=
  pushforward_stage_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t

theorem boundaryStageMap_zero :
    boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0 =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι :=
  pushforward_stage_embedding_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr

private theorem liftBoundaryResolution_isoZero_hom :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (pushforward_blowup_sequence_iso_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr)

theorem lifted_ideal_comap_boundary_stage_map (t : ℕ) (ht : t ≤ s.length)
    (hIdx8 : ∀ i < t, ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i))) :
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  revert ht hIdx8
  induction t with
  | zero =>
    intro ht hIdx8
    have e1 : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult 0).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0) =
          I₀.comap (boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0 ≫
            (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom) := by
      rw [BlowupSequenceData.controlledIdeal_zero]
      exact (Scheme.IdealSheafData.comap_comp ..).symm
    have e2 : boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0 ≫
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
          s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
      rw [liftBoundaryResolution_isoZero_hom hres hno T j hj I₀ E₀ s hpr,
        boundaryStageMap_zero hres hno T j hj I₀ E₀ s hpr]
      exact Category.comp_id _
    have hIdealZero : s.ideal 0 =
        I₀.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      s.boundary5.trans (Scheme.IdealSheafData.comap_comp ..).symm
    exact e1.trans ((congrArg (fun f => I₀.comap f) e2).trans hIdealZero.symm)
  | succ t IH =>
    intro ht hIdx8
    have htLt : t < s.length := ht
    have hComapEq : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
      IH (Nat.le_of_succ_le ht) (fun i hi => hIdx8 i (Nat.lt_succ_of_lt hi))
    have h0 := BlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
      (hIdx8 t (Nat.lt_succ_self t))
    rw [lift_boundary_center_eq_pushforward hres hno T j hj I₀ E₀ s hpr t] at h0
    have hIndexJ : exceptionalIdeal (s.stepMap2 t) (s.center t) ^ T.mult * s.ideal (t + 1) =
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
          (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)).comap (s.stepMap2 t) := by
      rw [hComapEq]
      exact s.idealStep t htLt
    exact comap_transform_of_factorizations
      (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)
      (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) (s.stepMap2 t)
      (boundaryStageMap_succ_comp_map hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      (exceptionalIdeal_isLocallyPrincipal (s.step_center_spec t htLt)) T.mult
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult (t + 1))
      (s.ideal (t + 1)) h0 hIndexJ

end BoundaryStepCompatibility

end SchemeGeometry

end
