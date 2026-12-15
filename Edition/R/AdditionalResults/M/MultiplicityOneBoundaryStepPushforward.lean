/- Reading edition
Identifies the unit component branch with the restricted boundary problem and shows that
its resolution pushes forward to the ambient boundary step at multiplicity one.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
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

private theorem pushforward_of_sequence_data {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]
    (B : BlowupSequence2 S) (B' : BlowupSequence2 X)
    (h : IsSequencePushforward ι (BlowupSequenceData.ofBlowupSequence B).toBlowupSequence B') : IsSequencePushforward ι B B' := by
  unfold IsSequencePushforward at h ⊢
  simp only [BlowupSequenceData.toBlowupSequence_stepMap] at h
  exact h

private theorem algorithm_sequence_heq_of_eq (L : ResolutionAlgorithm.{u}) {A B : ResolutionProblem.{u}} (h : A = B) :
    HEq ((L A).toBlowupSequence2) ((L B).toBlowupSequence2) := by
  subst h
  exact HEq.rfl

theorem sequence_pushforward_of_length_zero {S X : Scheme.{u}} (ι : S ⟶ X)
    [IsClosedImmersion ι] (sourceSeq : BlowupSequence2 S) (B : BlowupSequence2 X)
    (hBS : sourceSeq.length = 0) (hB : B.length = 0) :
    IsSequencePushforward ι sourceSeq B := by
  have key : ∀ i : ℕ, i ≤ sourceSeq.length → i = 0 := by
    intro i hi
    omega
  unfold IsSequencePushforward
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg sourceSeq.obj2 (key i hi)) ≫ sourceSeq.isoZero.hom ≫ ι ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.obj2 (key i hi)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem pushforward_of_marked_sequence_data (T : ResolutionProblem.{u}) (s : T.Resolution3)
    {Y : Scheme.{u}} (ι : T.scheme ⟶ Y) [IsClosedImmersion ι] (B : BlowupSequence2 Y)
    (h : IsSequencePushforward ι (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.toBlowupSequence B) :
    IsSequencePushforward ι s.toBlowupSequence2 B := by
  rw [MarkedBlowupSequenceData.ofMarkedSequence_toBlowupSequenceData] at h
  exact pushforward_of_sequence_data ι s.toBlowupSequence2 B h

namespace BoundaryStepCompatibility

theorem identity_ideal_comap_of_pushforward (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hIdealEq14 : T.ideal = pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    (BoundaryStepCompatibility.identityPullbackIdeal T).comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
  unfold BoundaryStepCompatibility.identityPullbackIdeal
  rw [Scheme.IdealSheafData.comap_id, hIdealEq14]
  exact comap_map_of_closed_immersion _ J

theorem identity_boundary_erase_comap (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((BoundaryStepCompatibility.identityPullbackBoundary T).eraseIdx j)) =
      List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (T.boundary.eraseIdx j) := by
  unfold BoundaryStepCompatibility.identityPullbackBoundary
  have h1 : List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary
      = T.boundary := by
    simp [Scheme.IdealSheafData.comap_id]
  rw [h1]
  have hlen : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  rw [← hlen, List.take_length]

theorem top_branch_eq_restricted_problem (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hIdealEq14 : T.ideal = pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    BoundaryStepCompatibility.boundaryProblemOfTop T j hj =
      T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j)) := by
  have h1 := BoundaryStepCompatibility.identity_ideal_comap_of_pushforward T j hj J hIdealEq14
  have h2 := BoundaryStepCompatibility.identity_boundary_erase_comap T j hj
  unfold BoundaryStepCompatibility.boundaryProblemOfTop BoundaryStepCompatibility.restrictedBoundaryProblem ResolutionProblem.subst
  rw [h1, h2]

end BoundaryStepCompatibility

theorem boundary_step_pushforward_mult_one (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hdim : T.dim ≤ n) (hO : T.OrderBoundedByMult)
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2, T.DifferentialPowerCondition hft)
    (hj : j < T.boundary.length) (hm : T.mult = 1)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hSubstStd : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).Valid3)
    (hSubst : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).dim < T.dim)
    (hIdealEq14 : T.ideal = pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    IsSequencePushforward (T.boundary.get ⟨j, hj⟩).subschemeι
      (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j)))).toBlowupSequence2
      ((resolutionComponents hres).stepAlgorithm L j T).toBlowupSequence2 := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    BoundaryStepCompatibility.is_noetherian_of_standard T hV
  by_cases hcs : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have hsub : (↑T.ideal.support : Set ↥T.scheme) ⊆ orderLocus T.ideal T.mult := by
      intro x hx
      rw [hm]
      exact (mem_order_locus_one_iff T.ideal x).mpr hx
    rw [hcs] at hsub
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := Set.subset_empty_iff.mp hsub
    have hIdealTop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_empty T.ideal).mpr hsupp
    have hJTop : J = ⊤ := by
      have h2 : (pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J).comap
          (T.boundary.get ⟨j, hj⟩).subschemeι = J :=
        comap_map_of_closed_immersion (T.boundary.get ⟨j, hj⟩).subschemeι J
      rw [← hIdealEq14, hIdealTop] at h2
      rw [← h2]
      simp
    have h0 : orderLocus (⊤ : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData) 1
        = (∅ : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      simp [order_locus_top_of_pos]
    have hSubstSpec : orderLocus
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).ideal
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).mult =
        (∅ : Set ↥(T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).scheme) := by
      rw [ResolutionProblem.subst_ideal, ResolutionProblem.subst_mult, hJTop, hm]
      exact h0
    refine sequence_pushforward_of_length_zero _ _ _ ?_ ?_
    · exact hL.invariance _ hSubstStd (lt_of_lt_of_le hSubst hdim) hSubstSpec
    · exact stepAlgorithm_length_zero_of_empty_locus hres n L j T hV hdim hO
        (hD hV.locallyOfFiniteType) hj hcs
  · have hIdealTop2 : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ :=
      hAlgorithm.boundary_ideal_top_of_pushforward_one T hV j hj J hm hSubstStd hIdealEq14
    rcases BoundaryStepCompatibility.boundary_step_decomposition hres hAlgorithm L j T hV hj hO
        (hD hV.locallyOfFiniteType) hcs with
      ⟨-, hpr, hDerived3, hStep17⟩ | ⟨hNonzero, -⟩
    · have hT : BoundaryStepCompatibility.boundaryProblemOfTop T j hj =
          T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)) :=
        BoundaryStepCompatibility.top_branch_eq_restricted_problem T j hj J hIdealEq14
      have hHEq : HEq ((L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).toBlowupSequence2)
          ((L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toBlowupSequence2) := algorithm_sequence_heq_of_eq L hT
      have hE : (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).toBlowupSequence2 =
          (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toBlowupSequence2 := eq_of_heq hHEq
      rw [stepAlgorithm_eq_boundaryStep, hStep17 hDerived3, ← hE,
        BlowupSequenceData.toMarked_toPrincipalization_eq]
      have inst : IsClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
      exact @pushforward_of_marked_sequence_data (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)
        (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) T.scheme
        (T.boundary.get ⟨j, hj⟩).subschemeι inst _
        (pushforward_blowup_sequence_spec (T.boundary.get ⟨j, hj⟩).subschemeι
          (MarkedBlowupSequenceData.ofMarkedSequence (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj))).toBlowupSequenceData
          hres blowup_preserves_noetherian hpr)
    · exact absurd hIdealTop2 hNonzero

end SchemeGeometry

end
