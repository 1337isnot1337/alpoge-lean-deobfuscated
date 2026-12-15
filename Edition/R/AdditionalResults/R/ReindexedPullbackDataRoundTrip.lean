/- Reading edition
Shows that reindexed pullback data between blowup sequences transfers in both directions
across the conversion to and from functorial blowup sequences, checking lengths, stage
maps, pullback squares, centers and omitted stages.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.F.FlatBaseChangeCompatibility
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.O.OrderLocusContainmentAlongBlowups
import R.AdditionalResults.B.BoundaryResidualResolutionCertificates
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.M.MixedResolutionResidualOrderDescent
import R.AdditionalResults.R.ReindexedBlowupPullbacksAndAvoidedCenters
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.M.MarkedTransformsAlongReindexedPullbacks
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem marked_toPrincipalization_structureMap {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    s.toPrincipalization2.toBlowupSequence2.structureMap2 i = s.proj i :=
  (s.proj_eq_sequence_proj i).symm

theorem seqPullback_congr_problem (F : ResolutionAlgorithm.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (ideal6 : B.IdealSheafData) (mult3 : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (strQOne strQTwo : Q ⟶ Spec (CommRingCat.of k₂)) (hDimLe9 idealQTwo : Q.IdealSheafData) (multLeft monoQTwo : ℕ)
    (hMono12 boundaryQTwo : List Q.IdealSheafData)
    (hp : strQOne = strQTwo) (hI : hDimLe9 = idealQTwo) (hm : multLeft = monoQTwo) (hE : hMono12 = boundaryQTwo)
    (h : isPullbackAfterOmittingEmptyCenters q (F (ResolutionProblem.mk k₂ Q strQOne hDimLe9 multLeft hMono12)).toBlowupSequence2
        (F (ResolutionProblem.mk k₁ B pB ideal6 mult3 EB)).toBlowupSequence2) :
    isPullbackAfterOmittingEmptyCenters q (F (ResolutionProblem.mk k₂ Q strQTwo idealQTwo monoQTwo boundaryQTwo)).toBlowupSequence2
      (F (ResolutionProblem.mk k₁ B pB ideal6 mult3 EB)).toBlowupSequence2 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem isMonomialOnOrderLocus_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : MonomialInvariant.IsMonomialOnOrderLocus (ResolutionProblem.mk k X p₁ I₁ m₁ E₁)) :
    MonomialInvariant.IsMonomialOnOrderLocus (ResolutionProblem.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem BlowupSequenceData.roundtrip_length {X : Scheme.{u}} (s : BlowupSequence2 X) :
    (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.length = s.length := by
  rw [BlowupSequenceData.toBlowupSequence_length]
  rfl

private theorem roundtrip_modelOver {X : Scheme.{u}} (s : BlowupSequence2 X) (j : ℕ) :
    (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.obj2 j = s.obj2 j :=
  (BlowupSequenceData.toBlowupSequence_modelOver _ j).trans (BlowupSequenceData.ofBlowupSequence_obj s j)

private theorem le_length_of_le_roundtrip {X : Scheme.{u}} (s : BlowupSequence2 X) {j : ℕ}
    (hj : j ≤ (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.length) : j ≤ s.length := by
  rw [BlowupSequenceData.roundtrip_length] at hj
  exact hj

private theorem le_roundtrip_length {X : Scheme.{u}} (s : BlowupSequence2 X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.length := by
  rw [BlowupSequenceData.roundtrip_length]
  exact hj

theorem BlowupSequenceData.roundtrip_structureMap {X : Scheme.{u}} (t : BlowupSequence2 X) (j : ℕ) :
    (BlowupSequenceData.ofBlowupSequence t).toBlowupSequence.structureMap2 j = t.structureMap2 j :=
  (BlowupSequenceData.toBlowupSequence_proj (BlowupSequenceData.ofBlowupSequence t) j).trans (BlowupSequenceData.ofBlowupSequence_proj t j)

namespace ReindexedPullbackData

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}

private def roundtripStageMap (c : ReindexedPullbackData φ s' s) (j : ℕ)
    (hj : j ≤ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length) :
    (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.obj2 j ⟶ (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.obj2 (c.idx j) :=
  eqToHom (roundtrip_modelOver s' j) ≫ c.map j (le_length_of_le_roundtrip s' hj) ≫
    eqToHom (roundtrip_modelOver s (c.idx j)).symm

private theorem roundtrip_idx_length (c : ReindexedPullbackData φ s' s) :
    c.idx (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length = (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.length := by
  rw [BlowupSequenceData.roundtrip_length s', BlowupSequenceData.roundtrip_length s]
  exact c.lenEq

private theorem roundtrip_idx_lt_length (c : ReindexedPullbackData φ s' s) :
    ∀ j : ℕ, j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length →
      c.idx j < (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.length := by
  intro j hj
  rw [BlowupSequenceData.roundtrip_length] at hj
  rw [BlowupSequenceData.roundtrip_length]
  exact c.idxZero j hj

private theorem roundtrip_idx_strictMono (c : ReindexedPullbackData φ s' s) :
    ∀ j : ℕ, j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [BlowupSequenceData.roundtrip_length] at hj
  exact c.monoStep j hj

private theorem roundtripStageMap_eq (c : ReindexedPullbackData φ s' s) (j : ℕ)
    (hj : j ≤ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length) :
    roundtripStageMap c j hj = c.map j (le_length_of_le_roundtrip s' hj) := by
  show 𝟙 (s'.obj2 j) ≫ c.map j (le_length_of_le_roundtrip s' hj) ≫ 𝟙 (s.obj2 (c.idx j))
      = c.map j (le_length_of_le_roundtrip s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem is_pullback_of_eq {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem roundtrip_isPullback (c : ReindexedPullbackData φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length),
      IsPullback (roundtripStageMap c j hj) ((BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.structureMap2 j)
        ((BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.structureMap2 (c.idx j)) φ := by
  intro j hj
  exact is_pullback_of_eq (roundtripStageMap_eq c j hj).symm
    (BlowupSequenceData.roundtrip_structureMap s' j).symm
    (BlowupSequenceData.roundtrip_structureMap s (c.idx j)).symm rfl
    (c.isPullback j (le_length_of_le_roundtrip s' hj))

private theorem ofBlowup_dropUnit {W : Scheme.{u}} (t : BlowupSequence2 W) {i i' : ℕ}
    (h : i ≤ i') : (BlowupSequenceData.ofBlowupSequence t).dropUnit h = t.dropUnit h := by
  induction h with
  | refl =>
      have e1 : (BlowupSequenceData.ofBlowupSequence t).dropUnit (le_refl i) = 𝟙 ((BlowupSequenceData.ofBlowupSequence t).obj i) := by
        rw [BlowupSequenceData.transition_map_refl]
      have e2 : t.dropUnit (le_refl i) = 𝟙 (t.obj2 i) := by
        rw [BlowupSequence2.transition_refl2]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have hStepEq13 : (BlowupSequenceData.ofBlowupSequence t).dropUnit (Nat.le_succ m) = t.stepMap2 m :=
        (BlowupSequenceData.transition_succ_eq_map (BlowupSequenceData.ofBlowupSequence t) m).trans (BlowupSequenceData.ofBlowupSequence_map t m)
      have h1 : (BlowupSequenceData.ofBlowupSequence t).dropUnit (Nat.le_trans hm (Nat.le_succ m))
          = (BlowupSequenceData.ofBlowupSequence t).dropUnit (Nat.le_succ m) ≫ (BlowupSequenceData.ofBlowupSequence t).dropUnit hm :=
        (BlowupSequenceData.transition_comp2 (BlowupSequenceData.ofBlowupSequence t) hm (Nat.le_succ m)).symm
      have hDropComp : (BlowupSequenceData.ofBlowupSequence t).dropUnit (Nat.le_succ m) ≫ (BlowupSequenceData.ofBlowupSequence t).dropUnit hm
          = t.stepMap2 m ≫ (BlowupSequenceData.ofBlowupSequence t).dropUnit hm :=
        congrArg (fun f : t.obj2 (m + 1) ⟶ t.obj2 m => f ≫ (BlowupSequenceData.ofBlowupSequence t).dropUnit hm) hStepEq13
      have h2b : t.stepMap2 m ≫ (BlowupSequenceData.ofBlowupSequence t).dropUnit hm
          = t.stepMap2 m ≫ t.dropUnit hm :=
        congrArg (fun g : t.obj2 m ⟶ t.obj2 i => t.stepMap2 m ≫ g) ih
      have h3 : t.stepMap2 m ≫ t.dropUnit hm = t.dropUnit (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [BlowupSequence2.step_eq_transition]
        exact BlowupSequence2.transition_comp t hm (Nat.le_succ m)
      exact h1.trans (hDropComp.trans (h2b.trans h3))

private theorem roundtrip_dropUnit {W : Scheme.{u}} (t : BlowupSequence2 W) {i i' : ℕ}
    (h : i ≤ i') : (BlowupSequenceData.ofBlowupSequence t).toBlowupSequence.dropUnit h = t.dropUnit h :=
  (BlowupSequenceData.underlying_sequence_transition_eq (BlowupSequenceData.ofBlowupSequence t) h).trans (ofBlowup_dropUnit t h)

private theorem roundtrip_stepMap {W : Scheme.{u}} (t : BlowupSequence2 W) (i : ℕ) :
    (BlowupSequenceData.ofBlowupSequence t).toBlowupSequence.stepMap2 i = t.stepMap2 i :=
  (BlowupSequence2.step_eq_transition ((BlowupSequenceData.ofBlowupSequence t).toBlowupSequence) i).trans
    ((roundtrip_dropUnit t (Nat.le_succ i)).trans
      (BlowupSequence2.step_eq_transition t i).symm)

private theorem roundtrip_step (c : ReindexedPullbackData φ s' s) :
    ∀ (j : ℕ) (hj : j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length),
      (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.stepMap2 j ≫ roundtripStageMap c j (le_of_lt hj) =
        roundtripStageMap c (j + 1) hj ≫
          (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.dropUnit (le_of_lt (roundtrip_idx_strictMono c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [BlowupSequenceData.roundtrip_length] at h
    exact h
  rw [roundtripStageMap_eq c j (le_of_lt hj), roundtripStageMap_eq c (j + 1) hj,
    roundtrip_stepMap, roundtrip_dropUnit]
  exact c.step j hlt

private theorem eq_to_hom_comp_eq_to_hom_eq_self {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem roundtrip_center (c : ReindexedPullbackData φ s' s) :
    ∀ (j : ℕ) (hj : j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length),
      (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.center j =
        ((BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.center (c.idx j)).comap (roundtripStageMap c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (BlowupSequenceData.roundtrip_length s'))
  have hStepEq13 : roundtripStageMap c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eq_to_hom_comp_eq_to_hom_eq_self (roundtrip_modelOver s' j) (roundtrip_modelOver s (c.idx j)).symm
      (c.map j (le_length_of_le_roundtrip s' (le_of_lt hj)))
  rw [hStepEq13]
  exact c.centerComap j hj'

private theorem roundtrip_center_ne_top (c : ReindexedPullbackData φ s' s) :
    ∀ j : ℕ, j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length →
      (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (BlowupSequenceData.roundtrip_length s'))
  exact c.center_ne_top j hj'

private theorem roundtrip_omitted (c : ReindexedPullbackData φ s' s) :
    ∀ i : ℕ, i < (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.length →
      (∀ j : ℕ, j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length → c.idx j ≠ i) →
      ∀ z : ↥((BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.obj2 i),
        z ∈ ((BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.structureMap2 i).base z := by
  intro i hi hGapIdx z hz x'
  have hi' : i < s.length := by
    rw [BlowupSequenceData.roundtrip_length] at hi
    exact hi
  have hIdxNe : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine hGapIdx j ?_
    rw [BlowupSequenceData.roundtrip_length]
    exact hj
  have h := c.omitted i hi' hIdxNe z hz x'
  rw [BlowupSequenceData.roundtrip_structureMap s i]
  exact h

def toData2 (c : ReindexedPullbackData φ s' s) :
    ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence where
  idx := c.idx
  map := roundtripStageMap c
  lenEq := roundtrip_idx_length c
  idxZero := roundtrip_idx_lt_length c
  monoStep := roundtrip_idx_strictMono c
  isPullback := roundtrip_isPullback c
  step := roundtrip_step c
  centerComap := roundtrip_center c
  center_ne_top := roundtrip_center_ne_top c
  omitted := roundtrip_omitted c

private def unroundStageMap
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj2 j ⟶ s.obj2 (c.idx j) :=
  eqToHom (roundtrip_modelOver s' j).symm ≫ c.map j (le_roundtrip_length s' hj) ≫
    eqToHom (roundtrip_modelOver s (c.idx j))

private theorem unround_idx_length
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    c.idx s'.length = s.length := by
  have h := c.lenEq
  rw [BlowupSequenceData.roundtrip_length s', BlowupSequenceData.roundtrip_length s] at h
  exact h

private theorem unround_idx_lt_length
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length := by
    rw [BlowupSequenceData.roundtrip_length]
    exact hj
  have h := c.idxZero j hj'
  rw [BlowupSequenceData.roundtrip_length] at h
  exact h

private theorem unround_idx_strictMono
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.monoStep j ?_
  rw [BlowupSequenceData.roundtrip_length]
  exact hj

private theorem unroundStageMap_eq
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence)
    (j : ℕ) (hj : j ≤ s'.length) :
    unroundStageMap c j hj = c.map j (le_roundtrip_length s' hj) :=
  eq_to_hom_comp_eq_to_hom_eq_self (roundtrip_modelOver s' j).symm (roundtrip_modelOver s (c.idx j))
    (c.map j (le_roundtrip_length s' hj))

private theorem unround_isPullback
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (unroundStageMap c j hj) (s'.structureMap2 j) (s.structureMap2 (c.idx j)) φ := by
  intro j hj
  exact is_pullback_of_eq (unroundStageMap_eq c j hj).symm (BlowupSequenceData.roundtrip_structureMap s' j)
    (BlowupSequenceData.roundtrip_structureMap s (c.idx j)) rfl
    (c.isPullback j (le_roundtrip_length s' hj))

private theorem unround_step
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.stepMap2 j ≫ unroundStageMap c j (le_of_lt hj) =
        unroundStageMap c (j + 1) hj ≫ s.dropUnit (le_of_lt (unround_idx_strictMono c j hj)) := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length := by
    rw [BlowupSequenceData.roundtrip_length]
    exact hj
  have key := c.step j hj'
  rw [roundtrip_stepMap, roundtrip_dropUnit] at key
  rw [unroundStageMap_eq c j (le_of_lt hj), unroundStageMap_eq c (j + 1) hj]
  exact key

private theorem unround_center
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (unroundStageMap c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length := by
    rw [BlowupSequenceData.roundtrip_length]
    exact hj
  have hStepEq13 : unroundStageMap c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eq_to_hom_comp_eq_to_hom_eq_self (roundtrip_modelOver s' j).symm (roundtrip_modelOver s (c.idx j))
      (c.map j (le_roundtrip_length s' (le_of_lt hj)))
  rw [hStepEq13]
  exact c.centerComap j hj'

private theorem unround_center_ne_top
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length := by
    rw [BlowupSequenceData.roundtrip_length]
    exact hj
  exact c.center_ne_top j hj'

private theorem unround_omitted
    (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.obj2 i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.structureMap2 i).base z := by
  intro i hi hGapIdx z hz x'
  have hi' : i < (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.length := by
    rw [BlowupSequenceData.roundtrip_length]
    exact hi
  have hIdxNe : ∀ j : ℕ, j < (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence.length → c.idx j ≠ i := by
    intro j hj
    refine hGapIdx j ?_
    rw [BlowupSequenceData.roundtrip_length] at hj
    exact hj
  have h := c.omitted i hi' hIdxNe z hz x'
  rw [BlowupSequenceData.roundtrip_structureMap s i] at h
  exact h

def unround (c : ReindexedPullbackData φ (BlowupSequenceData.ofBlowupSequence s').toBlowupSequence (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence) :
    ReindexedPullbackData φ s' s where
  idx := c.idx
  map := unroundStageMap c
  lenEq := unround_idx_length c
  idxZero := unround_idx_lt_length c
  monoStep := unround_idx_strictMono c
  isPullback := unround_isPullback c
  step := unround_step c
  centerComap := unround_center c
  center_ne_top := unround_center_ne_top c
  omitted := unround_omitted c

end ReindexedPullbackData

end SchemeGeometry

end
