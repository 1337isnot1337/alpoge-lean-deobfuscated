/- Reading edition
Combines monomial boundary guarantees with bounded-order tower compatibility to certify
nonempty admissible centers and an empty terminal order locus for boundary residual
resolution.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.M.MixedResolutionResidualOrderDescent
import R.AdditionalResults.M.MarkedBlowupStageTransportAndAppend
import R.AdditionalResults.M.MarkedStageCenterCertificates
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure MonomialBoundaryGuarantees (hinv : IsoTransportAxioms.{u}) : Prop where
  cert : ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
    ∀ i < (boundaryCenterAlgorithm hinv T).length,
      CenterCondition ((boundaryCenterAlgorithm hinv T).obj2 i)
        ((boundaryCenterAlgorithm hinv T).stageStructureMap i)
        ((boundaryCenterAlgorithm hinv T).ideal i) T.mult
        ((boundaryCenterAlgorithm hinv T).boundarySupport i)
        ((boundaryCenterAlgorithm hinv T).center i)
  center_nonempty : ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
    ∀ i < (boundaryCenterAlgorithm hinv T).length,
      (((boundaryCenterAlgorithm hinv T).center i).support :
        Set ↥((boundaryCenterAlgorithm hinv T).obj2 i)).Nonempty
  output_satisfies_requirement : ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
    MarkedBlowupSequence.isResolved (boundaryCenterAlgorithm hinv T)
  invariance : ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
    orderLocus T.ideal T.mult = ∅ → (boundaryCenterAlgorithm hinv T).length = 0

theorem order_locus_empty_comap_eqToHom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData)
    (c : ℕ) (hIndexJ : orderLocus J c = ∅) : orderLocus (J.comap (eqToHom h)) c = ∅ := by
  rw [order_locus_comap_eq_to_hom, hIndexJ, Set.preimage_empty]

private theorem order_locus_eq_empty_of_iso_comap (hinv : IsoTransportAxioms.{u}) {A B : Scheme.{u}}
    (e : A ≅ B) (J : B.IdealSheafData) (c : ℕ)
    (h : orderLocus (J.comap e.hom) c = ∅) : orderLocus J c = ∅ := by
  rw [hinv.order_locus_comap_smooth] at h
  have hb : ∀ y : ↥B, (e.hom) ((e.inv) y) = y := by
    intro y
    calc (e.hom) ((e.inv) y) = (e.inv ≫ e.hom) y := by simp
      _ = (𝟙 B) y := by rw [e.inv_hom_id]
      _ = y := by simp
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy⟩
  have hmem : (e.inv) y ∈ ⇑e.hom ⁻¹' orderLocus J c := by
    have hby : (e.hom) ((e.inv) y) = y := hb y
    simp only [Set.mem_preimage, hby]
    exact hy
  rw [h] at hmem
  simp at hmem

theorem boundary_residual_length_zero (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (f : ResolutionAlgorithm.{u}) (h : orderLocus T.ideal T.mult = ∅) :
    (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T f)).length = 0 := by
  simp [boundaryResidualResolution, h, trivialMarkedSequence_length]

abbrev residualTerminalProblem (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (f : ResolutionAlgorithm.{u}) : ResolutionProblem.{u} :=
  terminalResolutionProblem T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f))
    ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).ideal (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).length) T.mult

abbrev terminalBoundarySequence (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (f : ResolutionAlgorithm.{u}) :
    MarkedBlowupSequenceData
      ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).proj (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).length ≫ T.structureMap2)
      ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).ideal (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).length) T.mult
      ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).boundary (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).length) :=
  MarkedBlowupSequenceData.ofMarkedSequence (boundaryCenterAlgorithm hinv (residualTerminalProblem hinv T f))

theorem appendBoundaryPhase_eq_append (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (f : ResolutionAlgorithm.{u}) :
    appendBoundaryPhase hinv T (restrictAlgorithmToDimension T f) =
      (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T f)).append4 (terminalBoundarySequence hinv T f) hinv :=
  final_sequence_eq_append hinv T (restrictAlgorithmToDimension T f)

private theorem stage_cert_of_nonempty_center {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p I m E) (i : ℕ)
    (hNonzero : (((s.center i).support : Set ↥(s.obj2 i))).Nonempty)
    (hc : CenterCondition (s.obj2 i) (s.stageStructureMap i) (s.ideal i) m (s.boundarySupport i) (s.center i)) :
    StageCenterCertificate m ((MarkedBlowupSequenceData.ofMarkedSequence s).stage5 i) := by
  refine ⟨?_, ?_⟩
  · exact hNonzero
  · rw [MarkedBlowupSequenceData.stage_boundary_support_eq]
    exact hc

private theorem lt_length_of_lt_data_length {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p I m E) (i : ℕ)
    (hi : i < (MarkedBlowupSequenceData.ofMarkedSequence s).length) : i < s.length := by
  rwa [MarkedBlowupSequenceData.ofMarkedSequence_length] at hi

private theorem append_boundary_stage_certificate (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (hInvProp3 : MonomialBoundaryGuarantees hinv) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (appendBoundaryPhase hinv T (restrictAlgorithmToDimension T A)).length) :
    StageCenterCertificate T.mult ((appendBoundaryPhase hinv T (restrictAlgorithmToDimension T A)).stage5 i) := by
  have hResolution4 := locus_phase_monomial_on_order_locus hG hinv hspec hT hdim
  rw [final_sequence_eq_append hinv T (restrictAlgorithmToDimension T A)] at hi ⊢
  refine MarkedBlowupSequenceData.append_preserves_stage_property _ _ hinv (fun D => StageCenterCertificate T.mult D)
    (stage_center_certificate_iso_invariant hG.auxiliary_divisor_iso_transport T.mult)
    (locus_phase_stage_cert hG hinv hspec hT hdim) ?_ i hi
  intro j hj
  have hj' := lt_length_of_lt_data_length
    (boundaryCenterAlgorithm hinv
      (terminalResolutionProblem T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))
        ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult))
    j hj
  exact stage_cert_of_nonempty_center
    (boundaryCenterAlgorithm hinv
      (terminalResolutionProblem T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))
        ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult))
    j
    (hInvProp3.center_nonempty _ hResolution4 j hj')
    (hInvProp3.cert _ hResolution4 j hj')

theorem boundary_residual_center_nonempty (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (hInvProp3 : MonomialBoundaryGuarantees hinv) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).length) :
    (((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).center i).support :
      Set ↥((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).obj2 i)).Nonempty := by
  by_cases hNonzero : (orderLocus T.ideal T.mult).Nonempty
  · rw [principalization_of_locus_nonempty hinv T (restrictAlgorithmToDimension T A) hNonzero] at hi ⊢
    exact (MarkedBlowupSequenceData.sequence_centers_of_stage_certificates (appendBoundaryPhase hinv T (restrictAlgorithmToDimension T A)) T.mult
      (append_boundary_stage_certificate hG hinv hInvProp3 hspec hT hdim)).1 i hi
  · exact absurd (boundary_residual_length_zero hinv T A
      (Set.not_nonempty_iff_eq_empty.mp hNonzero)) (by omega)

theorem boundary_residual_center_condition (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (hInvProp3 : MonomialBoundaryGuarantees hinv) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).length) :
    CenterCondition ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).obj2 i)
      ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).stageStructureMap i)
      ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).ideal i) T.mult
      ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).boundarySupport i)
      ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).center i) := by
  by_cases hNonzero : (orderLocus T.ideal T.mult).Nonempty
  · rw [principalization_of_locus_nonempty hinv T (restrictAlgorithmToDimension T A) hNonzero] at hi ⊢
    exact (MarkedBlowupSequenceData.sequence_centers_of_stage_certificates (appendBoundaryPhase hinv T (restrictAlgorithmToDimension T A)) T.mult
      (append_boundary_stage_certificate hG hinv hInvProp3 hspec hT hdim)).2 i hi
  · exact absurd (boundary_residual_length_zero hinv T A
      (Set.not_nonempty_iff_eq_empty.mp hNonzero)) (by omega)

private theorem order_locus_empty_of_index_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d : MarkedBlowupSequenceData p I m E) (i j : ℕ) (h : i = j) (c : ℕ)
    (hh : orderLocus (d.ideal i) c = ∅) : orderLocus (d.ideal j) c = ∅ := by
  subst h
  exact hh

private theorem terminal_locus_empty_ofMarkedSequence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p I m E) (c : ℕ) (h : orderLocus (s.ideal s.length) c = ∅) :
    orderLocus ((MarkedBlowupSequenceData.ofMarkedSequence s).ideal
      (MarkedBlowupSequenceData.ofMarkedSequence s).length) c = ∅ := by
  rw [MarkedBlowupSequenceData.ofMarkedSequence_length, MarkedBlowupSequenceData.ofMarkedSequence_ideal]
  exact h

private theorem terminal_order_locus_empty_append {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : IsoTransportAxioms.{u}) (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (ht : orderLocus (t.ideal t.length) m = ∅) :
    orderLocus ((s.append4 t hinv).ideal (s.append4 t hinv).length) m = ∅ := by
  have hlen : (s.append4 t hinv).length = s.length + t.length :=
    MarkedBlowupSequenceData.append_length s t hinv
  rcases Nat.eq_zero_or_pos t.length with h0 | hpos
  · refine order_locus_empty_of_index_eq (s.append4 t hinv) s.length (s.append4 t hinv).length
      (by omega) m ?_
    rw [MarkedBlowupSequenceData.append_ideal, MarkedBlowupSequenceData.appendIdeal_of_le s t (le_refl s.length)]
    refine order_locus_empty_comap_eqToHom _ _ _ ?_
    have hOrderLocusEmpty : orderLocus (t.ideal 0) m = ∅ :=
      order_locus_empty_of_index_eq t t.length 0 h0 m ht
    rw [t.boundary5] at hOrderLocusEmpty
    exact order_locus_eq_empty_of_iso_comap hinv t.isoZero _ _ hOrderLocusEmpty
  · refine order_locus_empty_of_index_eq (s.append4 t hinv) (s.length + t.length)
      (s.append4 t hinv).length hlen.symm m ?_
    rw [MarkedBlowupSequenceData.append_ideal_at_end s t hinv hpos]
    exact order_locus_empty_comap_eqToHom _ _ _ ht

theorem boundary_residual_output_satisfies (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (hInvProp3 : MonomialBoundaryGuarantees hinv) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) :
    MarkedBlowupSequence.isResolved (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)) := by
  by_cases hNonzero : (orderLocus T.ideal T.mult).Nonempty
  · have hResolution4 := locus_phase_monomial_on_order_locus hG hinv hspec hT hdim
    have hres := hInvProp3.output_satisfies_requirement _ hResolution4
    rw [MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top, MarkedBlowupSequence.final_ideal_def] at hres
    rw [principalization_of_locus_nonempty hinv T (restrictAlgorithmToDimension T A) hNonzero, MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top,
      MarkedBlowupSequence.final_ideal_def, MarkedBlowupSequenceData.toPrincipalization_length,
      MarkedBlowupSequenceData.toPrincipalization_ideal, final_sequence_eq_append hinv T (restrictAlgorithmToDimension T A)]
    exact terminal_order_locus_empty_append hinv _ _ (terminal_locus_empty_ofMarkedSequence _ T.mult hres)
  · rw [MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top, MarkedBlowupSequence.final_ideal_def,
      boundary_residual_length_zero hinv T A
        (Set.not_nonempty_iff_eq_empty.mp hNonzero),
      MarkedBlowupSequence.boundary5, hinv.order_locus_comap_smooth,
      Set.not_nonempty_iff_eq_empty.mp hNonzero, Set.preimage_empty]

end SchemeGeometry

end
