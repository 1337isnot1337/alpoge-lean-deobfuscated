/- Reading edition
Unfolds the step algorithm into the boundary step construction and shows its blowup
centers have nonempty support, that order stays at most the multiplicity, and that an
empty order locus gives length zero.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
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

theorem stepAlgorithm_eq_boundaryStep (hres : BlowupRestrictionProperty.{u})
    (L : ResolutionAlgorithm.{u}) (j : ℕ) (T : ResolutionProblem.{u}) :
    (resolutionComponents hres).stepAlgorithm L j T =
      BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T (fun S _ => L S) j := by
  rw [InductiveBuilder.stepAlgorithm_apply]
  rfl

private theorem pushforward_support_nonempty {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsClosedImmersion f) (J : X.IdealSheafData)
    (h : ((J.support : Set ↥X)).Nonempty) :
    (((pushforwardIdeal f J).support : Set ↥Y)).Nonempty := by
  have := hf
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ Set.range ⇑J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, -⟩ := hmem
  refine ⟨(J.subschemeι ≫ f) z, ?_⟩
  rw [pushforwardIdeal_eq_ker, Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

theorem BoundaryStepCompatibility.boundary_step_decomposition (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (L : ResolutionAlgorithm.{u}) (j : ℕ) (T : ResolutionProblem.{u})
    [IsNoetherian T.scheme]
    (hV : T.Valid3) (hj : j < T.boundary.length) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (hcs : orderLocus T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ ∧
        ∃ hpr : (MarkedBlowupSequenceData.ofMarkedSequence
            (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData.CentersAvoidComponents,
          ∃ hMarked2 : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
                (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).MarkedAdmissible
              T.structureMap2 T.ideal T.mult T.boundary,
            ∀ hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
                (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).MarkedAdmissible
              T.structureMap2 T.ideal T.mult T.boundary,
              BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T (fun S _ => L S) j =
                ((BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                    (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
                    (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).toMarked
                  T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2) ∨
      (BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ ∧
        ∃ hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj),
          ∃ hpr : (MarkedBlowupSequenceData.ofMarkedSequence
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData.CentersAvoidComponents,
            ∃ hMarked2 : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                  (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
                  (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr)).MarkedAdmissible
                T.structureMap2 T.ideal T.mult T.boundary,
              ∀ hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                  (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
                  (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr)).MarkedAdmissible
                T.structureMap2 T.ideal T.mult T.boundary,
                BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T (fun S _ => L S) j =
                  ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                      (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                        (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                        (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
                        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr)).toMarked
                    T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2) := by
  have hCosupportNe : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases hDataZ : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤
  · have hvalid := hAlgorithm.fibreStep T hV hO hD j hj hDataZ
    have hpr : (MarkedBlowupSequenceData.ofMarkedSequence
        (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData.CentersAvoidComponents :=
      hAlgorithm.sequenceCompat (BoundaryStepCompatibility.boundaryProblemOfTop T j hj) hvalid hvalid.one_le_mult
        (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))
    refine Or.inl ⟨hDataZ, hpr,
      hAlgorithm.boundaryTransform T hV hO hD j hj hDataZ hvalid
        (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr, ?_⟩
    intro hMarkedAdmissible
    exact BoundaryStepCompatibility.boundary_step_of_component_eq_top hres
      blowup_preserves_noetherian T (fun S _ => L S) j hj hcs hDataZ
      ⟨hAlgorithm.restricted_boundary_dim_lt T hV hCosupportNe j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
        (BoundaryStepCompatibility.identityPullbackBoundary T), inferInstance⟩ hpr hMarkedAdmissible
  · have hb := hAlgorithm.identity_is_boundary_blowup T hV j hj
    have hvalid := hAlgorithm.stageCondition T hV hO hD j hj hDataZ
    have hpr : (MarkedBlowupSequenceData.ofMarkedSequence
        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData.CentersAvoidComponents :=
      hAlgorithm.sequenceCompat (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj) hvalid hvalid.one_le_mult
        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))
    refine Or.inr ⟨hDataZ, hb, hpr,
      hAlgorithm.liftStep T hV hO hD j hj hDataZ hb hvalid
        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr, ?_⟩
    intro hMarkedAdmissible
    exact BoundaryStepCompatibility.boundary_step_of_component_ne_top hres
      blowup_preserves_noetherian T (fun S _ => L S) j hj hcs hDataZ hb
      ⟨hAlgorithm.restricted_boundary_dim_lt T hV hCosupportNe j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
        (BoundaryStepCompatibility.identityBlowupBoundary T j hj), inferInstance⟩ hpr hMarkedAdmissible

theorem BoundaryStepCompatibility.boundaryStep_centers_nonempty (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ) (T : ResolutionProblem.{u})
    (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i < (BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T
        (fun S _ => L S) j).length,
      (((BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T
          (fun S _ => L S) j).center i).support :
        Set ↥((BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T
          (fun S _ => L S) j).obj2 i)).Nonempty := by
  have := BoundaryStepCompatibility.is_noetherian_of_standard T hV
  by_cases hcs : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [BoundaryStepCompatibility.boundary_step_of_empty_orderLocus hres blowup_preserves_noetherian T
      (fun S _ => L S) j hj hcs]
    intro i hi
    rw [trivialMarkedSequence_length] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · have hCosupportNe : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases BoundaryStepCompatibility.boundary_step_decomposition hres hAlgorithm L j T hV hj hO hD hcs with
      ⟨hDataZ, hpr, hMarkedAdmissible, heq⟩ | ⟨hDataZ, hb, hpr, hMarkedAdmissible, heq⟩
    · have hvalid := hAlgorithm.fibreStep T hV hO hD j hj hDataZ
      have hLtBound : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).dim < n :=
        lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hCosupportNe j hj
          (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)) hdim
      have hlen : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
          (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).length
          = (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).length := by
        have h := pushforward_blowup_sequence_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData
          hres blowup_preserves_noetherian hpr
        calc (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
              (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
              (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).length
            = (MarkedBlowupSequenceData.ofMarkedSequence
                (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData.length := h
          _ = (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).length :=
              MarkedBlowupSequenceData.ofMarkedSequence_length _
      rw [heq hMarkedAdmissible]
      intro i hi
      rw [MarkedBlowupSequenceData.toPrincipalization_length, BlowupSequenceData.toMarked_length, hlen] at hi
      have hLiftEq33 : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
            (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
            (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).center i
          = pushforwardIdeal (pushforwardStageEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι
              (MarkedBlowupSequenceData.ofMarkedSequence
                (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData
              hres blowup_preserves_noetherian hpr i)
            ((L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).center i) := by
        have h := pushforward_blowup_sequence_center (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData
          hres blowup_preserves_noetherian hpr i
        simp only [MarkedBlowupSequenceData.ofMarkedSequence_center] at h
        exact h
      simp only [MarkedBlowupSequenceData.toPrincipalization_center, BlowupSequenceData.toMarked_center, hLiftEq33]
      exact pushforward_support_nonempty _
        (pushforward_stage_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData
          hres blowup_preserves_noetherian hpr i) _
        (hL.center_nonempty (BoundaryStepCompatibility.boundaryProblemOfTop T j hj) hvalid hLtBound i hi)
    · have hvalid := hAlgorithm.stageCondition T hV hO hD j hj hDataZ
      have hLtBound : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).dim < n :=
        lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hCosupportNe j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)) hdim
      have hlen : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
          (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr).length
          = (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).length := by
        have h := pushforward_blowup_sequence_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
          hres blowup_preserves_noetherian hpr
        calc (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr).length
            = (MarkedBlowupSequenceData.ofMarkedSequence
                (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData.length := h
          _ = (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).length :=
              MarkedBlowupSequenceData.ofMarkedSequence_length _
      rw [heq hMarkedAdmissible]
      intro i hi
      rw [MarkedBlowupSequenceData.toPrincipalization_length, BlowupSequenceData.toMarked_length,
        BlowupSequenceData.prependIdentityBlowup_length, hlen] at hi
      simp only [MarkedBlowupSequenceData.toPrincipalization_center, BlowupSequenceData.toMarked_center]
      cases i with
      | zero =>
        rw [BlowupSequenceData.prependIdentityBlowup_center_zero]
        refine Set.nonempty_iff_ne_empty.mpr ?_
        intro hE
        exact hDataZ ((Scheme.IdealSheafData.eq_top_iff_support_empty _).mpr hE)
      | succ k =>
        rw [BlowupSequenceData.prependIdentityBlowup_center_succ]
        have hk : k < (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).length := Nat.lt_of_succ_lt_succ hi
        have hLiftEq33 : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr).center k
            = pushforwardIdeal (pushforwardStageEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι
                (MarkedBlowupSequenceData.ofMarkedSequence
                  (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
                hres blowup_preserves_noetherian hpr k)
              ((L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).center k) := by
          have h := pushforward_blowup_sequence_center (T.boundary.get ⟨j, hj⟩).subschemeι
            (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
            hres blowup_preserves_noetherian hpr k
          simp only [MarkedBlowupSequenceData.ofMarkedSequence_center] at h
          exact h
        rw [hLiftEq33]
        exact pushforward_support_nonempty _
          (pushforward_stage_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
            (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
            hres blowup_preserves_noetherian hpr k) _
          (hL.center_nonempty (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj) hvalid hLtBound k hk)

theorem BoundaryStepCompatibility.boundaryStep_order_le_mult (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L : ResolutionAlgorithm.{u}) (j : ℕ) (T : ResolutionProblem.{u})
    (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i ≤ (BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T (fun S _ => L S) j).length,
      ∀ x : ↥((BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T
          (fun S _ => L S) j).obj2 i),
        orderAt ((BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T
          (fun S _ => L S) j).ideal i) x ≤ (T.mult : ℕ∞) := by
  have := BoundaryStepCompatibility.is_noetherian_of_standard T hV
  by_cases hcs : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [BoundaryStepCompatibility.boundary_step_of_empty_orderLocus hres blowup_preserves_noetherian T
      (fun S _ => L S) j hj hcs]
    intro i hi x
    rw [trivialMarkedSequence_length] at hi
    have hiZero : i = 0 := Nat.le_zero.mp hi
    subst hiZero
    have hIdealZero : (trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary).ideal 0
        = T.ideal := by
      rw [MarkedBlowupSequence.boundary5]
      exact Scheme.IdealSheafData.comap_id _
    rw [hIdealZero]
    exact (T.order_bounded_by_mult_iff.mp hO) x
  · rcases BoundaryStepCompatibility.boundary_step_decomposition hres hAlgorithm L j T hV hj hO hD hcs with
      ⟨hDataZ, hpr, hMarkedAdmissible, heq⟩ | ⟨hDataZ, hb, hpr, hMarkedAdmissible, heq⟩
    · have hvalid := hAlgorithm.fibreStep T hV hO hD j hj hDataZ
      have hlen : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
          (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).length
          = (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).length := by
        have h := pushforward_blowup_sequence_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData
          hres blowup_preserves_noetherian hpr
        calc (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
              (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)
              (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr).length
            = (MarkedBlowupSequenceData.ofMarkedSequence
                (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData.length := h
          _ = (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).length :=
              MarkedBlowupSequenceData.ofMarkedSequence_length _
      rw [heq hMarkedAdmissible]
      intro i hi x
      rw [MarkedBlowupSequenceData.toPrincipalization_length, BlowupSequenceData.toMarked_length, hlen] at hi
      simp only [MarkedBlowupSequenceData.toPrincipalization_ideal, BlowupSequenceData.toMarked_ideal]
      exact hAlgorithm.pointwiseCondition T hV hO hD j hj hDataZ hvalid
        (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr i hi x
    · have hvalid := hAlgorithm.stageCondition T hV hO hD j hj hDataZ
      have hlen : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
          (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr).length
          = (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).length := by
        have h := pushforward_blowup_sequence_length (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData
          hres blowup_preserves_noetherian hpr
        calc (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)
              (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr).length
            = (MarkedBlowupSequenceData.ofMarkedSequence
                (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj))).toBlowupSequenceData.length := h
          _ = (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).length :=
              MarkedBlowupSequenceData.ofMarkedSequence_length _
      rw [heq hMarkedAdmissible]
      intro i hi x
      rw [MarkedBlowupSequenceData.toPrincipalization_length, BlowupSequenceData.toMarked_length,
        BlowupSequenceData.prependIdentityBlowup_length, hlen] at hi
      simp only [MarkedBlowupSequenceData.toPrincipalization_ideal, BlowupSequenceData.toMarked_ideal]
      exact hAlgorithm.boundedPointwiseCondition T hV hO hD j hj hDataZ hb hvalid
        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr i hi x

theorem stepAlgorithm_length_zero_of_empty_locus (hres : BlowupRestrictionProperty.{u})
    (n : ℕ) (L : ResolutionAlgorithm.{u}) (j : ℕ) (T : ResolutionProblem.{u})
    (hV : T.Valid3) (hDimLe14 : T.dim ≤ n) (hOrderBounded : T.OrderBoundedByMult)
    (hDiffPower : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length)
    (hcs : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ((resolutionComponents hres).stepAlgorithm L j T).length = 0 := by
  rw [stepAlgorithm_eq_boundaryStep,
    BoundaryStepCompatibility.boundary_step_of_empty_orderLocus hres blowup_preserves_noetherian T
      (fun S _ => L S) j hj hcs]
  exact trivialMarkedSequence_length T.structureMap2 T.ideal T.mult T.boundary

theorem stepAlgorithm_centers_nonempty (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ) (T : ResolutionProblem.{u})
    (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i < ((resolutionComponents hres).stepAlgorithm L j T).length,
      ((((resolutionComponents hres).stepAlgorithm L j T).center i).support :
        Set ↥(((resolutionComponents hres).stepAlgorithm L j T).obj2 i)).Nonempty := by
  rw [stepAlgorithm_eq_boundaryStep]
  exact BoundaryStepCompatibility.boundaryStep_centers_nonempty hres hAlgorithm n L O hL j T hV hdim hO hD hj

theorem stepAlgorithm_order_le_mult (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L : ResolutionAlgorithm.{u}) (j : ℕ) (T : ResolutionProblem.{u})
    (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType) (hj : j < T.boundary.length) :
    ∀ i ≤ ((resolutionComponents hres).stepAlgorithm L j T).length,
      ∀ x : ↥(((resolutionComponents hres).stepAlgorithm L j T).obj2 i),
        orderAt (((resolutionComponents hres).stepAlgorithm L j T).ideal i) x ≤ (T.mult : ℕ∞) := by
  rw [stepAlgorithm_eq_boundaryStep]
  exact BoundaryStepCompatibility.boundaryStep_order_le_mult hres hAlgorithm n L j T hV hdim hO hD hj

end SchemeGeometry

end
