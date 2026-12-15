/- Reading edition
Combines skipped and matching blowup steps to establish reindexed pullback compatibility
of the monomial boundary center algorithm under suitable flat maps and smooth maps with
equivalent boundaries.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.ReindexedBlowupPullbacksAndAvoidedCenters
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.M.MarkedTransformsAlongReindexedPullbacks
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.B.BoundaryCenterAlgorithmCorrectness
import R.AdditionalResults.B.BoundaryCenterIterationAndStabilization
import R.AdditionalResults.M.MonomialBoundaryBlowupDescent
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.M.MonomialBoundaryInvariantPullback
import R.AdditionalResults.B.BoundaryPullbackFromOrderPreservation
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def ReindexedPullbackData.transportMarkedSequences {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} (g : Y ⟶ X)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    {s₁ s₂ : MarkedBlowupSequenceData q I' m' E'} {t₁ t₂ : MarkedBlowupSequenceData p I m E}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (c : ReindexedPullbackData g s₁.toPrincipalization2.toBlowupSequence2 t₁.toPrincipalization2.toBlowupSequence2) :
    ReindexedPullbackData g s₂.toPrincipalization2.toBlowupSequence2 t₂.toPrincipalization2.toBlowupSequence2 := by
  subst hs
  subst ht
  exact c

noncomputable abbrev ResolutionProblem.fieldPullbackWithBoundary (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : ResolutionProblem.{u} :=
  (T.pullbackOverField Y k' q g).withBoundary E'

private theorem not_mem_top_support {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'

private theorem not_mem_support_of_comap_top {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.mem_support_comap_iff.mpr hz
  rw [htop] at hmem
  exact not_mem_top_support y hmem

private theorem flat_terminal_map {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) : AlgebraicGeometry.Flat c.finalMap :=
  MorphismProperty.of_isPullback c.is_pullback_final_map.flip inferInstance

private theorem marked_stages_noetherian {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : MarkedBlowupSequenceData p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact noetherian_of_iso d.toBlowupSequenceData.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact noetherian_of_blowup (d.toBlowupSequenceData.stepSpec n hn)

private theorem terminal_center_ne_top_of_admissible {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (h : MarkedBlowupSequenceData.BoundaryCenterAdmissible s) : s.terminalBoundaryCenter ≠ ⊤ := h.1

private theorem iterated_sequence_zero_length (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u}) :
    (iteratedSequence hinv T 0).length = 0 := trivialMarkedData_length _ _ _ _

private theorem reindexed_pullback_of_single_step {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : BlowupSequenceData A) (t' : BlowupSequenceData B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (hFlat3 : AlgebraicGeometry.Flat ψ)
    (hCenterEq4 : t'.center 0 = (t.center 0).comap ψ) (hNonzero : t'.center 0 ≠ ⊤) :
    Nonempty (ReindexedPullbackData φ t'.toBlowupSequence t.toBlowupSequence) := by
  have := hFlat3
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : isBlowup (t.map 0) (t.center 0) := t.stepSpec 0 hlt
  have hB' : isBlowup (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.stepSpec 0 hlt'
    rwa [hCenterEq4] at h
  obtain ⟨qq, -, hqqSpec⟩ := hB.exists_isPullback_of_flat ψ hB'
  refine ⟨ReindexedPullbackData.ofSingleStep φ t t' ht ht' qq ?_ ?_ hNonzero⟩
  · rw [hψ]
    exact hqqSpec
  · rw [hψ]
    exact hCenterEq4

private theorem skip_step_of_center_comap_top {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IsoTransportAxioms.{u}) (S : MarkedBlowupSequenceData p₁ I₁ m₁ E₁)
    (S' : MarkedBlowupSequenceData p₂ I₂ m₂ E₂) (hS : MarkedBlowupSequenceData.BoundaryCenterAdmissible S)
    (c : ReindexedPullbackData g S'.toBlowupSequence S.toBlowupSequence)
    (htop : (S.terminalBoundaryCenter).comap c.finalMap = ⊤) :
    Nonempty (ReindexedPullbackData g S'.toBlowupSequence (MarkedBlowupSequenceData.boundaryCenterStep hinv S).toBlowupSequence) := by
  have := hg
  have : AlgebraicGeometry.Flat c.finalMap := flat_terminal_map c
  have hVanish8 : ∀ i : ℕ, i < (S.boundaryCenterBlowup hS).toBlowupSequenceData.length →
      ∀ z : ↥((S.boundaryCenterBlowup hS).toBlowupSequenceData.obj i),
        z ∈ ((S.boundaryCenterBlowup hS).toBlowupSequenceData.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.finalMap.base y ≠ ((S.boundaryCenterBlowup hS).toBlowupSequenceData.proj i).base z := by
    intro i hi z hz y heq
    have hlen : (S.boundaryCenterBlowup hS).toBlowupSequenceData.length = 1 :=
      MarkedBlowupSequenceData.boundary_center_blowup_length ..
    have hIEqZero : i = 0 := by omega
    subst hIEqZero
    have hzSupport : ((S.boundaryCenterBlowup hS).toBlowupSequenceData.proj 0).base z ∈ S.terminalBoundaryCenter.support := hz
    have hz2 : c.finalMap.base y ∈ S.terminalBoundaryCenter.support := by
      rw [heq]
      exact hzSupport
    exact not_mem_support_of_comap_top c.finalMap S.terminalBoundaryCenter htop y hz2
  have hInvariantEq : (trivialMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData.length = 0 := trivialMarkedData_length _ _ _ _
  have e := ReindexedPullbackData.ofFlatAvoidance c.finalMap (S.boundaryCenterBlowup hS).toBlowupSequenceData hVanish8
    (trivialMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData hInvariantEq
  have c2 := ReindexedPullbackData.append4 S.toBlowupSequenceData (S.boundaryCenterBlowup hS).toBlowupSequenceData
    S'.toBlowupSequenceData
    (trivialMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData c e
  refine ⟨?_⟩
  rw [MarkedBlowupSequenceData.boundary_center_step_eq_append hinv S hS, MarkedBlowupSequenceData.append_toBlowupSequenceData]
  exact ReindexedPullbackData.dropEmptySourceTail g S'.toBlowupSequenceData
    (S.appendedSequence (S.boundaryCenterBlowup hS)).toBlowupSequence
    (trivialMarkedData (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toBlowupSequenceData hInvariantEq c2

private theorem match_steps_of_center_comap_eq {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : IsoTransportAxioms.{u}) (S : MarkedBlowupSequenceData p₁ I₁ m₁ E₁)
    (S' : MarkedBlowupSequenceData p₂ I₂ m₂ E₂) (hS : MarkedBlowupSequenceData.BoundaryCenterAdmissible S)
    (hS' : MarkedBlowupSequenceData.BoundaryCenterAdmissible S') (c : ReindexedPullbackData g S'.toBlowupSequence S.toBlowupSequence)
    (hCenterEq4 : S'.terminalBoundaryCenter = (S.terminalBoundaryCenter).comap c.finalMap) :
    Nonempty (ReindexedPullbackData g (MarkedBlowupSequenceData.boundaryCenterStep hinv S').toBlowupSequence
      (MarkedBlowupSequenceData.boundaryCenterStep hinv S).toBlowupSequence) := by
  have := hg
  have : AlgebraicGeometry.Flat c.finalMap := flat_terminal_map c
  have h1 : (S'.boundaryCenterBlowup hS').toBlowupSequenceData.isoZero.hom ≫ c.finalMap ≫
      (S.boundaryCenterBlowup hS).toBlowupSequenceData.isoZero.inv
      = c.finalMap ≫ (S.boundaryCenterBlowup hS).toBlowupSequenceData.isoZero.inv :=
    Category.id_comp _
  have h2 : c.finalMap ≫ (S.boundaryCenterBlowup hS).toBlowupSequenceData.isoZero.inv = c.finalMap :=
    Category.comp_id _
  have hconj : (S'.boundaryCenterBlowup hS').toBlowupSequenceData.isoZero.hom ≫ c.finalMap ≫
      (S.boundaryCenterBlowup hS).toBlowupSequenceData.isoZero.inv = c.finalMap := h1.trans h2
  obtain ⟨e⟩ := reindexed_pullback_of_single_step c.finalMap
    (S.boundaryCenterBlowup hS).toBlowupSequenceData
    (S'.boundaryCenterBlowup hS').toBlowupSequenceData (MarkedBlowupSequenceData.boundary_center_blowup_length ..)
    (MarkedBlowupSequenceData.boundary_center_blowup_length ..) c.finalMap hconj
    (flat_terminal_map c) hCenterEq4 (terminal_center_ne_top_of_admissible S' hS')
  refine ⟨?_⟩
  rw [MarkedBlowupSequenceData.boundary_center_step_eq_append hinv S hS,
    MarkedBlowupSequenceData.boundary_center_step_eq_append hinv S' hS',
    MarkedBlowupSequenceData.append_toBlowupSequenceData, MarkedBlowupSequenceData.append_toBlowupSequenceData]
  exact ReindexedPullbackData.append4 S.toBlowupSequenceData (S.boundaryCenterBlowup hS).toBlowupSequenceData
    S'.toBlowupSequenceData (S'.boundaryCenterBlowup hS').toBlowupSequenceData c e

private theorem center_comap_top_or_selected (hBasic : BoundaryIntersectionHypotheses.{u})
    (problem : ResolutionProblem.{u})
    (targetScheme : Scheme.{u}) (k' : Type u) [algBasic : Field k'] (structMap3 : targetScheme ⟶ Spec (CommRingCat.of k'))
    (φ : targetScheme ⟶ problem.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : targetScheme.IdealSheafData) (E2 : List targetScheme.IdealSheafData)
    (hMonomialOld : MonomialInvariant.IsMonomialOnOrderLocus problem)
    (hMonomialNew : MonomialInvariant.IsMonomialOnOrderLocus (@ResolutionProblem.mk k' algBasic targetScheme structMap3 I' problem.mult E2))
    (hI' : I' = problem.ideal.comap φ)
    (hBoundaryEquiv5 : ResolutionProblem.BoundaryEquiv E2 (problem.boundary.map fun D => D.comap φ))
    (hFinalPullback : ∀ (A : problem.scheme.IdealSheafData) (y : ↥targetScheme),
      orderAt (A.comap φ) y = orderAt A (φ y)) :
    (minBoundaryCardinality I' problem.mult E2 ≠ 0 → minBoundaryCardinality problem.ideal problem.mult problem.boundary ≠ 0) ∧
      (minBoundaryCardinality problem.ideal problem.mult problem.boundary ≠ 0 →
        ((selectedBoundaryCenter problem.ideal problem.mult problem.boundary).comap φ = ⊤ ∨
          (minBoundaryCardinality I' problem.mult E2 ≠ 0 ∧
            selectedBoundaryCenter I' problem.mult E2 = (selectedBoundaryCenter problem.ideal problem.mult problem.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have hModifiedSpec : (@ResolutionProblem.mk k' algBasic targetScheme structMap3 (problem.ideal.comap φ) problem.mult E2).withBoundary
      (problem.boundary.map fun D => D.comap φ) = problem.pullbackOverField targetScheme k' structMap3 φ :=
    ResolutionProblem.mk_congr2 targetScheme problem.mult rfl rfl rfl
  have hPullbackValid : MonomialInvariant.IsMonomialOnOrderLocus (problem.pullbackOverField targetScheme k' structMap3 φ) := by
    rw [← hModifiedSpec]
    exact MonomialInvariant.replace_boundary_of_equiv hBasic _ hMonomialNew _ hBoundaryEquiv5
  have hP : MonomialInvariant.BoundaryPullbackHypotheses problem targetScheme k' structMap3 φ :=
    MonomialInvariant.BoundaryPullbackHypotheses.of_flat_order_preserving hBasic problem hMonomialOld.valid targetScheme k' structMap3 φ hPullbackValid.valid hFinalPullback
  have hInvProp : minBoundaryCardinality (problem.pullbackOverField targetScheme k' structMap3 φ).ideal (problem.pullbackOverField targetScheme k' structMap3 φ).mult
      (problem.pullbackOverField targetScheme k' structMap3 φ).boundary = minBoundaryCardinality (problem.ideal.comap φ) problem.mult E2 :=
    (MonomialInvariant.minCard_eq_of_boundary_equiv (problem.ideal.comap φ) problem.mult hBoundaryEquiv5).symm
  have hPullbackIdealSpec : selectedBoundaryCenter (problem.pullbackOverField targetScheme k' structMap3 φ).ideal (problem.pullbackOverField targetScheme k' structMap3 φ).mult
      (problem.pullbackOverField targetScheme k' structMap3 φ).boundary = selectedBoundaryCenter (problem.ideal.comap φ) problem.mult E2 :=
    (MonomialInvariant.centerIdeal_eq_of_boundary_equiv (problem.ideal.comap φ) problem.mult hBoundaryEquiv5).symm
  refine ⟨?_, ?_⟩
  · intro hNonzero
    have hne' : minBoundaryCardinality (problem.pullbackOverField targetScheme k' structMap3 φ).ideal (problem.pullbackOverField targetScheme k' structMap3 φ).mult
        (problem.pullbackOverField targetScheme k' structMap3 φ).boundary ≠ 0 := by
      rw [hInvProp]
      exact hNonzero
    exact (MonomialInvariant.min_card_ne_zero_and_le_pullback hBasic problem targetScheme k' structMap3 φ hMonomialOld hPullbackValid hP hne').1
  · intro h0
    by_cases hz : minBoundaryCardinality (problem.pullbackOverField targetScheme k' structMap3 φ).ideal (problem.pullbackOverField targetScheme k' structMap3 φ).mult
        (problem.pullbackOverField targetScheme k' structMap3 φ).boundary = 0
    · exact Or.inl (MonomialInvariant.center_comap_top_of_zero_or_lt hBasic problem targetScheme k' structMap3 φ hMonomialOld hPullbackValid hP h0
        (Or.inl hz))
    · have hle := (MonomialInvariant.pullback_min_zero_or_invariant_le hBasic problem targetScheme k' structMap3 φ hMonomialOld hPullbackValid
        hP).resolve_left hz
      rw [MonomialInvariant.boundary_invariant_le_iff] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (MonomialInvariant.center_comap_top_of_zero_or_lt hBasic problem targetScheme k' structMap3 φ hMonomialOld hPullbackValid hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← hInvProp]
          exact hz
        · rw [← hPullbackIdealSpec]
          exact MonomialInvariant.field_pullback_center_of_invariants_eq hBasic problem targetScheme k' structMap3 φ hMonomialOld hPullbackValid hP
            hm.symm hx.symm
            (MonomialInvariant.selected_indices_eq_image_of_sorted_eq problem targetScheme k' structMap3 φ hs)

private theorem reindexed_boundary_step_alternatives
    (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (hE : ResolutionProblem.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (T.fieldPullbackWithBoundary Y k' q g E'))
    (hSplit23 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structureMap2 = pB →
      ∀ (ideal6 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@ResolutionProblem.mk T.base T.instField B pB ideal6 T.mult EB).Valid3 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z))
    (S : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (S' : MarkedBlowupSequenceData (T.fieldPullbackWithBoundary Y k' q g E').structureMap2
      (T.fieldPullbackWithBoundary Y k' q g E').ideal (T.fieldPullbackWithBoundary Y k' q g E').mult
      (T.fieldPullbackWithBoundary Y k' q g E').boundary)
    (hMonomialOld : MonomialInvariant.IsMonomialOnOrderLocus (finalProblem T S))
    (hMonomialNew : MonomialInvariant.IsMonomialOnOrderLocus
      (finalProblem (T.fieldPullbackWithBoundary Y k' q g E') S'))
    (c : ReindexedPullbackData g S'.toBlowupSequence S.toBlowupSequence) :
    (MarkedBlowupSequenceData.BoundaryCenterAdmissible S' →
        minBoundaryCardinality (finalProblem T S).ideal (finalProblem T S).mult
          (finalProblem T S).boundary ≠ 0) ∧
      (MarkedBlowupSequenceData.BoundaryCenterAdmissible S →
        Nonempty (ReindexedPullbackData g S'.toBlowupSequence
            (MarkedBlowupSequenceData.boundaryCenterStep hinv S).toBlowupSequence) ∨
          (MarkedBlowupSequenceData.BoundaryCenterAdmissible S' ∧
            Nonempty (ReindexedPullbackData g
              (MarkedBlowupSequenceData.boundaryCenterStep hinv S').toBlowupSequence
              (MarkedBlowupSequenceData.boundaryCenterStep hinv S).toBlowupSequence))) := by
  classical
  have hgFlat : AlgebraicGeometry.Flat g := hg
  have hgFlatInst : @AlgebraicGeometry.Flat (T.fieldPullbackWithBoundary Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.finalMap := flat_terminal_map c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    marked_stages_noetherian hT.valid.is_noetherian S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    marked_stages_noetherian hT'.valid.is_noetherian S'
  obtain ⟨resData, hComparisonSpec⟩ := ReindexedPullbackData.terminal_ideal_and_boundary_pullback S S' c rfl hE hN hN'
  have hsq : IsPullback c.finalMap (S'.proj S'.length) (S.proj S.length) g := by
    rw [MarkedBlowupSequenceData.proj_eq_sequence_proj S S.length,
      MarkedBlowupSequenceData.proj_eq_sequence_proj S' S'.length]
    exact c.is_pullback_final_map
  have hFinalPullback : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      orderAt (A.comap c.finalMap) y = orderAt A (c.finalMap y) :=
    fun A y => hSplit23 (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.structureMap2) rfl
      (S.ideal S.length) (S.boundary S.length) hMonomialOld.valid (S'.obj S'.length) c.finalMap
      (S'.proj S'.length) hsq A y
  have hImported := center_comap_top_or_selected hBasic (finalProblem T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.finalMap
    (flat_terminal_map c) (S'.ideal S'.length) (S'.boundary S'.length)
    hMonomialOld hMonomialNew resData hComparisonSpec hFinalPullback
  refine ⟨fun hValidity => hImported.1
    (min_boundary_card_ne_zero_of_admissible (T.fieldPullbackWithBoundary Y k' q g E') S' hValidity), ?_⟩
  intro hInvariant30
  have h0 := min_boundary_card_ne_zero_of_admissible T S hInvariant30
  rcases hImported.2 h0 with hVanish8 | ⟨hne', hNonzeroSpec⟩
  · exact Or.inl
      (skip_step_of_center_comap_top g hg hinv S S' hInvariant30 c hVanish8)
  · have hValidity : MarkedBlowupSequenceData.BoundaryCenterAdmissible S' :=
      admissible_of_min_boundary_card_ne_zero hBasic (T.fieldPullbackWithBoundary Y k' q g E') S'
        hMonomialNew hne'
    exact Or.inr ⟨hValidity, match_steps_of_center_comap_eq g hg hinv S S' hInvariant30 hValidity c hNonzeroSpec⟩

private theorem exists_reindexed_pullback_iterate
    (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (hE : ResolutionProblem.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (T.fieldPullbackWithBoundary Y k' q g E'))
    (hSplit23 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structureMap2 = pB →
      ∀ (ideal6 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@ResolutionProblem.mk T.base T.instField B pB ideal6 T.mult EB).Valid3 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z))
    (n : ℕ) :
    n ≤ stableLength hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        MarkedBlowupSequenceData.BoundaryCenterAdmissible (iteratedSequence hinv (T.fieldPullbackWithBoundary Y k' q g E') j')) ∧
      Nonempty (ReindexedPullbackData g
        (iteratedSequence hinv (T.fieldPullbackWithBoundary Y k' q g E') j).toBlowupSequence
        (iteratedSequence hinv T n).toBlowupSequence) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine ReindexedPullbackData.ofFlatAvoidance g (iteratedSequence hinv T 0).toBlowupSequenceData ?_
      (iteratedSequence hinv (T.fieldPullbackWithBoundary Y k' q g E') 0).toBlowupSequenceData
      (iterated_sequence_zero_length hinv (T.fieldPullbackWithBoundary Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [iterated_sequence_zero_length hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < stableLength hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, hjBound5, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have hInvariant30 : MarkedBlowupSequenceData.BoundaryCenterAdmissible (iteratedSequence hinv T n) :=
      admissible_before_stop_index hinv T.structureMap2 T.ideal T.mult T.boundary n hn'
    rcases (reindexed_boundary_step_alternatives hBasic hinv T Y k' q g hg E' hT hE hT' hSplit23
      (iteratedSequence hinv T n)
      (iteratedSequence hinv (T.fieldPullbackWithBoundary Y k' q g E') j)
      (monomial_final_problem_iterate hBasic hinv T hT n)
      (monomial_final_problem_iterate hBasic hinv
        (T.fieldPullbackWithBoundary Y k' q g E') hT' j) c).2 hInvariant30 with h | ⟨hValidity, h⟩
    · exact ⟨j, hjBound5, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact hjBound5 j' h1
      · rw [h1]
        exact hValidity

theorem boundary_algorithm_flat_pullback
    (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (hE : ResolutionProblem.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus (T.fieldPullbackWithBoundary Y k' q g E'))
    (hSplit23 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structureMap2 = pB →
      ∀ (ideal6 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@ResolutionProblem.mk T.base T.instField B pB ideal6 T.mult EB).Valid3 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z)) :
    isPullbackAfterOmittingEmptyCenters g
      (boundaryCenterAlgorithm hinv (T.fieldPullbackWithBoundary Y k' q g E')).toBlowupSequence2
      (boundaryCenterAlgorithm hinv T).toBlowupSequence2 := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, hjBound5, hc⟩ := exists_reindexed_pullback_iterate hBasic hinv T Y k' q g hg E'
    hT hE hT' hSplit23 (stableLength hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have hNotStep : ¬ MarkedBlowupSequenceData.BoundaryCenterAdmissible
      (iteratedSequence hinv (T.fieldPullbackWithBoundary Y k' q g E') j) := by
    intro hValidity
    refine (reindexed_boundary_step_alternatives hBasic hinv T Y k' q g hg E' hT hE hT' hSplit23
      (iteratedSequence hinv T (stableLength hinv T))
      (iteratedSequence hinv (T.fieldPullbackWithBoundary Y k' q g E') j)
      (monomial_final_problem_iterate hBasic hinv T hT
        (stableLength hinv T))
      (monomial_final_problem_iterate hBasic hinv
        (T.fieldPullbackWithBoundary Y k' q g E') hT' j) c).1 hValidity ?_
    exact min_boundary_card_eq_zero_at_stable hBasic hinv T hT
  have hInvariant : boundaryCenterStopIndex hinv (T.fieldPullbackWithBoundary Y k' q g E').structureMap2
      (T.fieldPullbackWithBoundary Y k' q g E').ideal (T.fieldPullbackWithBoundary Y k' q g E').mult
      (T.fieldPullbackWithBoundary Y k' q g E').boundary = j :=
    stop_index_eq_of_first_stable hinv (T.fieldPullbackWithBoundary Y k' q g E').structureMap2
      (T.fieldPullbackWithBoundary Y k' q g E').ideal (T.fieldPullbackWithBoundary Y k' q g E').mult
      (T.fieldPullbackWithBoundary Y k' q g E').boundary j
      ((MarkedBlowupSequenceData.length_stable_iff_not_admissible hinv
        (trivialMarkedData (T.fieldPullbackWithBoundary Y k' q g E').structureMap2
          (T.fieldPullbackWithBoundary Y k' q g E').ideal (T.fieldPullbackWithBoundary Y k' q g E').mult
          (T.fieldPullbackWithBoundary Y k' q g E').boundary) j).mpr hNotStep) hjBound5
  rw [boundary_center_algorithm_eq, boundary_center_algorithm_eq, boundary_center_sequence_eq_iterate,
    boundary_center_sequence_eq_iterate, hInvariant]
  exact ReindexedPullbackData.is_reindexed_pullback c

private theorem smooth_of_pullback_square {X Y B Q : Scheme.{u}} {hm : Y ⟶ X}
    [AlgebraicGeometry.Smooth hm] {b : B ⟶ X} {a : Q ⟶ B} {b' : Q ⟶ Y}
    (hsq : IsPullback a b' b hm) : AlgebraicGeometry.Smooth a :=
  MorphismProperty.of_isPullback hsq.flip inferInstance

theorem boundary_algorithm_smooth_pullback
    (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (_hq : h ≫ T.structureMap2 = q) (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus ((T.pullbackAlong Y q h).withBoundary E')) :
    isPullbackAfterOmittingEmptyCenters h
      (boundaryCenterAlgorithm hinv ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
      (boundaryCenterAlgorithm hinv T).toBlowupSequence2 := by
  have : AlgebraicGeometry.Flat h := inferInstance
  have hBoundaryEquiv5 : ResolutionProblem.BoundaryEquiv E' (T.boundary.map fun D => D.comap h) := hE.symm
  have hTypeProp : MonomialInvariant.IsMonomialOnOrderLocus (T.fieldPullbackWithBoundary Y T.base q h E') := hT'
  have hSplit23 : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structureMap2 = pB →
      ∀ (ideal6 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@ResolutionProblem.mk T.base T.instField B pB ideal6 T.mult EB).Valid3 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b h →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z) := by
    intro B b pB hBase ideal6 EB hvalid Q a b' hsq A z
    have : CharZero T.base := hvalid.charZero
    have : AlgebraicGeometry.Smooth pB := hvalid.smooth
    have : AlgebraicGeometry.Smooth a := smooth_of_pullback_square hsq
    exact order_at_comap_smooth T.base pB a A z
  exact boundary_algorithm_flat_pullback hBasic hinv T Y T.base q h E' hT hBoundaryEquiv5 hTypeProp hSplit23

end SchemeGeometry

end
