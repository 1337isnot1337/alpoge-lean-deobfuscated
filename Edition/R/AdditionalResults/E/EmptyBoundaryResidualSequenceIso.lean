/- Reading edition
Shows that under bounded order and tower compatibility, residual resolution with empty
boundary yields a blowup sequence isomorphic to the original algorithm's sequence.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundedOrderSupremaAndMixedPowers
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.B.BoundaryResidualResolutionCertificates
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.B.BoundaryFactorizationAlongBlowups
import R.AdditionalResults.M.MixedResolutionResidualOrderDescent
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem BlowupSequence2.sequence_iso_of_length_zero {X : Scheme.{u}} (B B' : BlowupSequence2 X)
    (h : B.length = 0) (h' : B'.length = 0) : B.IsSequenceIso B' := by
  have hl : (BlowupSequenceData.ofBlowupSequence B).length = 0 := by
    rw [BlowupSequenceData.ofBlowupSequence_length]; exact h
  have hl' : (BlowupSequenceData.ofBlowupSequence B').length = 0 := by
    rw [BlowupSequenceData.ofBlowupSequence_length]; exact h'
  have hz : ∀ i : ℕ, i ≤ (BlowupSequenceData.ofBlowupSequence B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have hObjZeroTransport : ∀ p : (BlowupSequenceData.ofBlowupSequence B).obj 0 = (BlowupSequenceData.ofBlowupSequence B).obj 0,
      eqToIso p = Iso.refl ((BlowupSequenceData.ofBlowupSequence B).obj 0) := fun _ => rfl
  have hObjZeroTransportPrime : ∀ p : (BlowupSequenceData.ofBlowupSequence B').obj 0 = (BlowupSequenceData.ofBlowupSequence B').obj 0,
      eqToIso p = Iso.refl ((BlowupSequenceData.ofBlowupSequence B').obj 0) := fun _ => rfl
  have key : (BlowupSequenceData.ofBlowupSequence B).toBlowupSequence.IsSequenceIso (BlowupSequenceData.ofBlowupSequence B').toBlowupSequence := by
    refine BlowupSequenceData.is_sequence_iso_of_level_isos (BlowupSequenceData.ofBlowupSequence B) (BlowupSequenceData.ofBlowupSequence B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (BlowupSequenceData.ofBlowupSequence B).obj (hz i hi)) ≪≫
        (BlowupSequenceData.ofBlowupSequence B).isoZero ≪≫ (BlowupSequenceData.ofBlowupSequence B').isoZero.symm ≪≫
          eqToIso (congrArg (BlowupSequenceData.ofBlowupSequence B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [hObjZeroTransport, hObjZeroTransportPrime, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((BlowupSequenceData.to_of_blowup_sequence_iso B).symm.trans key).trans (BlowupSequenceData.to_of_blowup_sequence_iso B')

theorem MarkedBlowupSequenceData.principalization_iso_of_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : MarkedBlowupSequenceData p I m E) (h : d = d') :
    d.toPrincipalization2.toBlowupSequence2.IsSequenceIso d'.toPrincipalization2.toBlowupSequence2 := by
  subst h
  exact BlowupSequence2.sequenceIso_refl _

theorem resolution_iso_of_problem_fields_eq (f : ResolutionAlgorithm.{u}) (T : ResolutionProblem.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.structureMap2) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, structureMap2 := p,
          ideal := I, mult := m, boundary := E }).toBlowupSequence2.IsSequenceIso (f T).toBlowupSequence2 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact BlowupSequence2.sequenceIso_refl _

theorem MarkedBlowupSequence.monomial_transform_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p N μ E) (i : ℕ) :
    s.monomialTransform ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [MarkedBlowupSequence.monomialTransform_zero]
      simp
  | succ n ih =>
      rw [MarkedBlowupSequence.monomialTransform_succ, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem order_locus_append_eq_empty_of_pos {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoTransportAxioms.{u}) (ht : 0 < t.length)
    (h : orderLocus (t.ideal t.length) m = ∅) :
    orderLocus ((s.append4 t hinv).ideal (s.append4 t hinv).length) m = ∅ := by
  have hlen : (s.append4 t hinv).length = s.length + t.length :=
    MarkedBlowupSequenceData.append_length s t hinv
  rw [hlen, MarkedBlowupSequenceData.append_ideal_at_end s t hinv ht]
  exact order_locus_empty_comap_eqToHom _ _ _ h

theorem residual_sequence_iso_empty_boundary (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (hInvProp3 : MonomialBoundaryGuarantees hinv) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) :
    (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2.IsSequenceIso (A T).toBlowupSequence2 := by
  by_cases hcs : orderLocus T.ideal T.mult = ∅
  · exact BlowupSequence2.sequence_iso_of_length_zero _ _
      (boundary_residual_length_zero hinv T A hcs)
      (hspec.invariance T hT hdim hSplit23 hcs)
  · obtain ⟨x₁, hx₁⟩ : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := exists_order_at_eq_order_sup T.ideal hSplit23
    have hmax : orderSup T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := hSplit23 x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ orderAt T.ideal x₁ := hx₁
        have h2 := order_at_le_order_sup T.ideal hSplit23 x₁
        have h3 : (T.mult : ℕ∞) ≤ ((orderSup T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have hTrivialProp : terminalResidualIdeal T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.residual_part_of_empty_boundary T hT hE
    have hμ0 : terminalResidualOrder T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => orderSup N) hTrivialProp
      exact h.trans hmax
    have hmem : ((terminalResidualOrder T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ orderAt (terminalResidualIdeal T
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, hTrivialProp]
      exact hx₁
    have hcont : ResidualStepEnabled T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := residual_step_order_lt hG hinv hspec hT hdim
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ ResidualStepEnabled T (residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ terminalResidualOrder T (residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)) := hc.1
      omega
    have hIterZero : iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) 0
        = trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary := by
      simp only [iterateGlobalResidualOrder]
    have hIterStep : ∀ j : ℕ, ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) j) →
        iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) (j + 1)
          = residualResolutionStep hinv T (restrictAlgorithmToDimension T A) (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) j) := by
      intro j hj
      simp only [iterateGlobalResidualOrder]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have hStepOfNotDone : ∀ j : ℕ, ¬ ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) j) →
        iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) (j + 1) = iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) j := by
      intro j hj
      simp only [iterateGlobalResidualOrder]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hIterSucc : ∀ j : ℕ, iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) (j + 1)
        = residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
            (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [hIterStep 0 (by rw [hIterZero]; exact hcont), hIterZero]
      | succ j ih =>
          rw [hStepOfNotDone (j + 1) (by rw [ih]; exact hnot), ih]
    have hStageEq : globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)
        = residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
            (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) := by
      simp only [globalResidualOrderPhase]
      exact hIterSucc _
    have hResidual := residual_step_eq_append hG hinv hspec hT hdim
      (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hcont
    have hLenPos : 0 < (remarkedResidualSequence hG hspec hT hdim
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hcont).length := by
      rw [remarked_residual_sequence_length hG hspec hT hdim _ hcont]
      exact recursive_residual_length_pos hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : BlowupSequenceData Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.controlledIdeal I₁ m₁ j = d.controlledIdeal I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have hCongrMult : ∀ (Y : Scheme.{u}) (idealData2 : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        orderLocus idealData2 m₁ = ∅ → orderLocus idealData2 m₂ = ∅ := by
      intro Y idealData2 m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (terminalResidualProblem T
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)).Valid3 :=
      terminal_residual_problem_standard hG hT _ hcont
    have hInitialDimLe : (terminalResidualProblem T
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (terminal_problem_dim_le hG hT _ _ _) hdim
    have hInitialValid : (terminalResidualProblem T
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)).OrderBoundedByMult := by
      rw [ResolutionProblem.OrderBoundedByMult.eq_def]
      intro x
      exact order_at_le_terminal_residual_order hG hT
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) x
    have hInitialAlgorithm : MarkedBlowupSequence.isResolved
        (A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))) :=
      hspec.output_satisfies_requirement _ hTop hInitialDimLe hInitialValid
    have hLocusA : orderLocus
        ((A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).ideal
          (A (terminalResidualProblem T
            (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top _).mp hInitialAlgorithm
      rw [MarkedBlowupSequence.final_ideal_def] at h
      exact hCongrMult _ _ _ _ hμ0 h
    have hResidualIdeal : (remarkedResidualSequence hG hspec hT hdim
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hcont).ideal
        (remarkedResidualSequence hG hspec hT hdim
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hcont).length
        = (A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).ideal
          (A (terminalResidualProblem T
            (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).length := by
      have h1 := MarkedBlowupSequenceData.controlledIdeal_eq_ideal
        (MarkedBlowupSequenceData.ofMarkedSequence
          (A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))))
        (A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).length
        (le_of_eq (MarkedBlowupSequenceData.ofMarkedSequence_length _).symm)
      have h2 := MarkedBlowupSequenceData.ofMarkedSequence_ideal
        (A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)))
        (A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (MarkedBlowupSequenceData.ofMarkedSequence
          (A (terminalResidualProblem T
            (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)))).toBlowupSequenceData
        ((trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).ideal
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).length)
        (terminalResidualIdeal T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))
        T.mult (terminalResidualOrder T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))
        (A (terminalResidualProblem T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).length
        hTrivialProp.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have hLocusResidual : orderLocus ((remarkedResidualSequence hG hspec hT hdim
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hcont).ideal
        (remarkedResidualSequence hG hspec hT hdim
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [hResidualIdeal]
      exact hLocusA
    have hLocusIter : orderLocus ((residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)).ideal
        (residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [hResidual]
      exact order_locus_append_eq_empty_of_pos _ _ hinv hLenPos hLocusResidual
    have hIdealProperty2 : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        orderSupOn N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [orderSupOn.eq_def]
      simp
    have hFinalInactive : ¬ MixedStepEnabled T (residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
        (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ orderSupOn
          (terminalResidualIdeal T (residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
            (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)))
          (orderLocus ((residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
            (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)).ideal
            (residualResolutionStep hinv T (restrictAlgorithmToDimension T A)
              (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [hLocusIter, hIdealProperty2] at h1
      omega
    have hStageInactive : ¬ MixedStepEnabled T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) := by
      rw [hStageEq]
      exact hFinalInactive
    have hSequenceStep : ∀ (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (j : ℕ),
        ¬ MixedStepEnabled T (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s j) →
        iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s (j + 1)
          = iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s j := by
      intro s j hj
      simp only [iterateResidualOrderOnLocus]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) j
        = globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A) := by
      intro j
      induction j with
      | zero => simp only [iterateResidualOrderOnLocus]
      | succ j ih =>
          rw [hSequenceStep _ j (by rw [ih]; exact hStageInactive), ih]
    have hResultEqStage : residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A) = globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A) := by
      simp only [residualOrderOnLocusPhase]
      exact hp2 _
    have hLocusEmpty : orderLocus ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal
        (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult = ∅ := by
      rw [hResultEqStage, hStageEq]
      exact hLocusIter
    have hLengthZero : (terminalBoundarySequence hinv T A).length = 0 := by
      show (MarkedBlowupSequenceData.ofMarkedSequence
        (boundaryCenterAlgorithm hinv (residualTerminalProblem hinv T A))).length = 0
      rw [MarkedBlowupSequenceData.ofMarkedSequence_length]
      exact hInvProp3.invariance _
        (locus_phase_monomial_on_order_locus hG hinv hspec hT hdim) hLocusEmpty
    have hAlg : boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)
        = (appendBoundaryPhase hinv T (restrictAlgorithmToDimension T A)).toPrincipalization2 := by
      unfold boundaryResidualResolution
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((appendBoundaryPhase hinv T (restrictAlgorithmToDimension T A)).toPrincipalization2).toBlowupSequence2.IsSequenceIso
        ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).toPrincipalization2).toBlowupSequence2 := by
      rw [appendBoundaryPhase_eq_append hinv T A]
      exact MarkedBlowupSequenceData.append_empty_is_sequence_iso _ _ hinv hLengthZero
    have e2 : ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).toPrincipalization2).toBlowupSequence2.IsSequenceIso
        ((remarkedResidualSequence hG hspec hT hdim
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)
          hcont).toPrincipalization2).toBlowupSequence2 := by
      rw [hResultEqStage, hStageEq, hResidual]
      exact MarkedBlowupSequenceData.trivialMarked_append_is_sequence_iso T.structureMap2 T.ideal T.mult T.boundary _ hinv
    have hResidualEq : ((remarkedResidualSequence hG hspec hT hdim
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary)
          hcont).toPrincipalization2).toBlowupSequence2.IsSequenceIso
        (A (terminalResidualProblem T
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).toBlowupSequence2 := by
      simp only [remarkedResidualSequence, BlowupSequenceData.toMarked_toPrincipalization_eq,
        MarkedBlowupSequenceData.ofMarkedSequence_toBlowupSequenceData]
      exact BlowupSequenceData.to_of_blowup_sequence_iso _
    have hBlowupProp : (A (terminalResidualProblem T
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))).toBlowupSequence2.IsSequenceIso
        (A T).toBlowupSequence2 :=
      resolution_iso_of_problem_fields_eq A T
        ((trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).proj
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).length ≫ T.structureMap2)
        (terminalResidualIdeal T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))
        (terminalResidualOrder T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary))
        ((trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).boundary
          (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary).length)
        (by rw [trivialMarkedData_proj, Category.id_comp]) hTrivialProp hμ0 rfl
    exact e1.trans (e2.trans (hResidualEq.trans hBlowupProp))

end SchemeGeometry

end
