/- Reading edition
Identifies the kernel of each pushed-forward stage embedding with its indexed boundary
ideal and derives corresponding kernel properties for lifted boundary resolutions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryStepDivisorCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem pushforward_stage_zero_ker {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support) :
    AlgebraicGeometry.Scheme.Hom.ker (pushforwardStageEmbedding ι s hres hno hCenterEq4 0) =
      (AlgebraicGeometry.Scheme.Hom.ker ι).comap
        (pushforwardBlowupSequence ι s hres hno hCenterEq4).isoZero.hom := by
  have h1 : pushforwardStageEmbedding ι s hres hno hCenterEq4 0 = s.isoZero.hom ≫ ι :=
    pushforward_stage_embedding_zero ι s hres hno hCenterEq4
  have h2 : (AlgebraicGeometry.Scheme.Hom.ker ι).comap
      (pushforwardBlowupSequence ι s hres hno hCenterEq4).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker ι := by
    rw [pushforward_blowup_sequence_iso_zero]
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  rw [h1, h2]
  exact Scheme.Hom.ker_comp_of_isIso s.isoZero.hom ι

private theorem pushforward_stage_ker_boundary_induct {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι) :
    ∀ t : ℕ, t ≤ s.length →
      ∀ hjLt10 : j < ((pushforwardBlowupSequence ι s hres hno hCenterEq4).boundaryList2 E t).length,
        AlgebraicGeometry.Scheme.Hom.ker (pushforwardStageEmbedding ι s hres hno hCenterEq4 t) =
          ((pushforwardBlowupSequence ι s hres hno hCenterEq4).boundaryList2 E t).get ⟨j, hjLt10⟩ := by
  intro t
  induction t with
  | zero =>
      intro _ hjLt10
      simp only [List.get_eq_getElem] at hE ⊢
      rw [pushforward_stage_zero_ker]
      simp only [BlowupSequenceData.boundaryList_zero, List.getElem_map, hE]
  | succ n ih =>
      intro hn hjLt10
      have hn' : n < s.length := hn
      have hjn : j < ((pushforwardBlowupSequence ι s hres hno hCenterEq4).boundaryList2 E n).length := by
        rw [BlowupSequenceData.boundaryList_length]; omega
      rw [pushforward_stage_embedding_ker_succ ι s hres hno hCenterEq4 n hn', ih (le_of_lt hn') hjn]
      simp only [List.get_eq_getElem, BlowupSequenceData.boundaryList_succ]
      rw [List.getElem_append_left (by simpa using hjn), List.getElem_map]

theorem pushforward_stage_ker_eq_boundary {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : BlowupSequenceData S) (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u})
    (hCenterEq4 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι)
    (t : ℕ) (ht : t ≤ s.length)
    (hjLt10 : j < ((pushforwardBlowupSequence ι s hres hno hCenterEq4).boundaryList2 E t).length) :
    AlgebraicGeometry.Scheme.Hom.ker (pushforwardStageEmbedding ι s hres hno hCenterEq4 t) =
      ((pushforwardBlowupSequence ι s hres hno hCenterEq4).boundaryList2 E t).get ⟨j, hjLt10⟩ :=
  pushforward_stage_ker_boundary_induct ι s hres hno hCenterEq4 E j hj hE t ht hjLt10

namespace BoundaryStepCompatibility

variable (hres : BlowupRestrictionProperty.{u}) (hno : BlowupPreservesNoetherian.{u})

theorem top_boundary_stage_zero_ker (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr 0) =
      (T.boundary.get ⟨j, hj⟩).comap (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).isoZero.hom := by
  have h0 := pushforward_stage_zero_ker (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  exact h0

theorem non_top_boundary_stage_zero_ker (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr 0) =
      ((T.boundary.get ⟨j, hj⟩).comap
          (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).isoZero.hom).comap
        ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stepMap2 0) := by
  have h0 := pushforward_stage_zero_ker (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  have hA : (T.boundary.get ⟨j, hj⟩).comap
      (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  have hB : (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stepMap2 0
      = (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr).isoZero.hom := by
    rw [MarkedBlowupSequenceData.toPrincipalization_stepMap, BlowupSequenceData.toMarked_map,
      BlowupSequenceData.prependIdentityBlowup_map_zero]
    exact rfl
  rw [hA, hB]
  exact h0

theorem top_boundary_stage_ker_condition (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hPropT2 : T.OrderBoundedByMult) (hOrderT : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length) (hBoundaryTop : boundaryComponentIdeal T j hj = ⊤)
    (hRestrictedStandard : (boundaryProblemOfTop T j hj).Valid3)
    [AlgebraicGeometry.IsNoetherian T.scheme] (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary)
    (t : ℕ) (ht : t ≤ s.length) :
    IsSmoothEffectiveCartierDivisor ((liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).stageStructureMap t)
      (AlgebraicGeometry.Scheme.Hom.ker
        (boundaryStageMap hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr t)) := by
  have hjLt10 : j < ((pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr).boundaryList2 T.boundary t).length := by
    rw [BlowupSequenceData.boundaryList_length]; omega
  have htS : t ≤ (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length := by
    rw [MarkedBlowupSequenceData.ofMarkedSequence_length]; exact ht
  have hKerSubscheme2 : AlgebraicGeometry.Scheme.Hom.ker
      (pushforwardStageEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t) =
      ((pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr).boundaryList2 T.boundary t).get
          ⟨j, hjLt10⟩ :=
    pushforward_stage_ker_eq_boundary (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr T.boundary j hj
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _).symm t htS hjLt10
  have hLiftedBoundary : (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).boundary t =
      (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr).boundaryList2 T.boundary t := by
    rw [MarkedBlowupSequenceData.toPrincipalization_boundary, BlowupSequenceData.toMarked_boundary]
    exact rfl
  have hLiftedLen : (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).length =
      s.toBlowupSequence2.length := by
    have hh := pushforward_blowup_sequence_length (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr
    rw [MarkedBlowupSequenceData.ofMarkedSequence_length] at hh
    exact hh
  have htLeLiftedLen : t ≤ (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).toBlowupSequence2.length := by
    rw [MarkedBlowupSequenceData.toPrincipalization_length, BlowupSequenceData.toMarked_length, hLiftedLen]
    exact ht
  have hLiftedStep := MarkedBlowupSequence.simpleNormalCrossings_stage divisor_support_avoids_components hV
    (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible) t htLeLiftedLen
  have key : AlgebraicGeometry.Scheme.Hom.ker
      (pushforwardStageEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t) ∈
      (pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr).boundaryList2 T.boundary t := by
    rw [hKerSubscheme2]
    exact List.getElem_mem _
  have hKerSubscheme : AlgebraicGeometry.Scheme.Hom.ker
      (pushforwardStageEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t) ∈
      (liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).boundary t := by
    rw [hLiftedBoundary]
    exact key
  exact ((simple_normal_crossings_iff _ _).mp hLiftedStep).1 _ hKerSubscheme

end BoundaryStepCompatibility

end SchemeGeometry

end
