/- Reading edition
Tracks ideals and boundaries through matched and skipped blowup steps to prove terminal
ideal equality and boundary equivalence under flat reindexed pullback with Noetherian
stages.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformAwayFromCenter
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.F.FlatBaseChangeOfBlowups
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace SchemeGeometry

private theorem boundary_equiv_append_top {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ResolutionProblem.BoundaryEquiv (L ++ [⊤]) L := by
  rw [ResolutionProblem.boundary_equiv_iff]
  induction L with
  | nil => simp [ResolutionProblem.removeUnitIdeals]
  | cons D t ih =>
      simp only [ResolutionProblem.removeUnitIdeals, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

private theorem boundary_equiv_of_right_eq {X : Scheme.{u}} {A B C : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv A B) (e : C = B) : ResolutionProblem.BoundaryEquiv A C := by
  subst e
  exact h

private theorem top_pow_mul_ideal {X : Scheme.{u}} (J : X.IdealSheafData) (m : ℕ) :
    (⊤ : X.IdealSheafData) ^ m * J = J := by
  have e : (1 : X.IdealSheafData) = ⊤ := rfl
  rw [← e, one_pow, one_mul]

private theorem comap_comp_eqToHom2 {F : ℕ → Scheme.{u}} (G : ∀ n, (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).comap (f ≫ eqToHom (congrArg F h)) = (G a).comap f := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e, Category.comp_id]

private theorem map_comap_comp_eqToHom2 {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

private theorem marked_transform_of_center_comap_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (n : ℕ) (hn : n < s.length)
    {W : Scheme.{u}} (f : W ⟶ s.obj (n + 1))
    (hNoethStalk : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)))
    (hf : (s.center n).comap (f ≫ s.map n) = ⊤) :
    (s.ideal n).comap (f ≫ s.map n) = (s.ideal (n + 1)).comap f ∧
      ResolutionProblem.BoundaryEquiv ((s.boundary (n + 1)).map (fun D => D.comap f))
        ((s.boundary n).map (fun D => D.comap (f ≫ s.map n))) := by
  have := hNoethStalk
  have he : ((s.center n).comap (s.map n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hST : ∀ D : (s.obj n).IdealSheafData,
      (strictTransformIdeal (s.map n) (s.center n) D).comap f = D.comap (f ≫ s.map n) := by
    intro D
    rw [comap_strict_transform_of_center_top (s.map n) (s.center n) D f he,
      ← Scheme.IdealSheafData.comap_comp]
  constructor
  · have h1 := s.idealStep n hn
    simp only [exceptional_ideal_eq_comap] at h1
    have h2 := congrArg (fun J : (s.obj (n + 1)).IdealSheafData => J.comap f) h1
    rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow, he,
      top_pow_mul_ideal] at h2
    simpa [Scheme.IdealSheafData.comap_comp] using h2.symm
  · have hMapComp : ((fun D : (s.obj (n + 1)).IdealSheafData => D.comap f) ∘
        strictTransformIdeal (s.map n) (s.center n))
        = fun D => D.comap (f ≫ s.map n) := by
      funext D
      exact hST D
    rw [s.boundaryStep n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
      exceptional_ideal_eq_comap, he, hMapComp]
    exact boundary_equiv_append_top _

namespace ReindexedPullbackData

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def mapToStage {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj2 j ⟶ s.obj2 i :=
  c.map j hj ≫ s.dropUnit hi

theorem map_to_stage_def {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.mapToStage j hj i hi = c.map j hj ≫ s.dropUnit hi := rfl

theorem map_to_stage_idx {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) :
    c.mapToStage j hj (c.idx j) le_rfl = c.map j hj := by
  rw [map_to_stage_def, BlowupSequence2.transition_refl2, Category.comp_id]

theorem map_to_stage_eq_succ_comp {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j) :
    c.mapToStage j hj i (le_of_lt hi) = c.mapToStage j hj (i + 1) hi ≫ s.stepMap2 i := by
  simp only [map_to_stage_def, BlowupSequence2.step_eq_transition, Category.assoc, BlowupSequence2.transition_comp]

theorem map_to_stage_comp_proj {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.mapToStage j hj i hi ≫ s.structureMap2 i = s'.structureMap2 j ≫ φ := by
  rw [map_to_stage_def, Category.assoc, BlowupSequence2.transition_comp_structure_map]
  exact (c.isPullback j hj).w

private theorem idx_mono_on_stages {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) :
    ∀ b : ℕ, b ≤ s'.length → ∀ a : ℕ, a ≤ b → c.idx a ≤ c.idx b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      rw [Nat.le_zero.1 ha]
  | succ n ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (n + 1) with h | h
      · exact le_trans (ih (Nat.le_of_succ_le hb) a (Nat.lt_succ_iff.1 h))
          (le_of_lt (c.monoStep n hb))
      · have hae : a = n + 1 := le_antisymm ha h
        subst hae
        exact le_rfl

theorem idx_le_length {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases Nat.lt_or_ge j s'.length with h | h
  · exact le_of_lt (c.idxZero j h)
  · have hjEq : j = s'.length := le_antisymm hj h
    subst hjEq
    exact le_of_eq c.lenEq

theorem skipped_center_comap_eq_top {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j)
    (hGapIdx : ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i) :
    (s.center i).comap (c.mapToStage j hj i (le_of_lt hi)) = ⊤ := by
  have hilt : i < s.length := lt_of_lt_of_le hi (c.idx_le_length j hj)
  have hw : c.mapToStage j hj i (le_of_lt hi) ≫ s.structureMap2 i = s'.structureMap2 j ≫ φ :=
    c.map_to_stage_comp_proj j hj i (le_of_lt hi)
  rw [Scheme.IdealSheafData.eq_top_iff_support_empty]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  refine c.omitted i hilt hGapIdx _ hy ((s'.structureMap2 j).base y) ?_
  have hb : (c.mapToStage j hj i (le_of_lt hi) ≫ s.structureMap2 i).base y
      = (s'.structureMap2 j ≫ φ).base y := by rw [hw]
  simpa using hb.symm

theorem idx_ne_between_successive {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) (j : ℕ) (hj : j + 1 ≤ s'.length) (i : ℕ)
    (hlo : c.idx j < i) (hhi : i < c.idx (j + 1)) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' hIndexEq22
  rcases Nat.lt_or_ge j' (j + 1) with h | h
  · have hm := idx_mono_on_stages c j (Nat.le_of_succ_le hj) j' (Nat.lt_succ_iff.1 h)
    omega
  · have hm := idx_mono_on_stages c j' (le_of_lt hj') (j + 1) h
    omega

theorem idx_ne_of_lt_initial {s' : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (c : ReindexedPullbackData φ s' s) (i : ℕ) (hi : i < c.idx 0) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' hIndexEq22
  have hm := idx_mono_on_stages c j' (le_of_lt hj') 0 (Nat.zero_le _)
  omega

theorem flat_map {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Flat (c.map j hj) := by
  have h : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat) := inferInstance
  exact h.of_isPullback (c.isPullback j hj).flip inferInstance

theorem matched_step_is_pullback {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j < s'.length) :
    IsPullback (c.mapToStage (j + 1) hj (c.idx j + 1) (c.monoStep j hj))
      (s'.stepMap2 j) (s.stepMap2 (c.idx j)) (c.map j (le_of_lt hj)) := by
  have hIdxLt3 : c.idx j < s.length := c.idxZero j hj
  have hbl : isBlowup (s.stepMap2 (c.idx j)) (s.center (c.idx j)) :=
    s.step_center_spec _ hIdxLt3
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map j (le_of_lt hj)
  have hbj : isBlowup (s'.stepMap2 j) (s'.center j) := s'.step_center_spec j hj
  have hBlowup : isBlowup (s'.stepMap2 j) ((s.center (c.idx j)).comap (c.map j (le_of_lt hj))) := by
    rw [← c.centerComap j hj]
    exact hbj
  obtain ⟨q, hq, hsq⟩ := hbl.exists_isPullback_of_flat (c.map j (le_of_lt hj)) hBlowup
  have hCenterProp2 : isEffectiveCartierIdeal ((s'.center j).comap (s'.stepMap2 j)) := by
    unfold SchemeGeometry.isBlowup at hbj
    exact hbj.1
  have hCartier2 : isEffectiveCartierIdeal
      ((s.center (c.idx j)).comap (s'.stepMap2 j ≫ c.map j (le_of_lt hj))) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, ← c.centerComap j hj]
    exact hCenterProp2
  have hStepComp : c.mapToStage (j + 1) hj (c.idx j + 1) (c.monoStep j hj) ≫ s.stepMap2 (c.idx j)
      = s'.stepMap2 j ≫ c.map j (le_of_lt hj) := by
    rw [← c.map_to_stage_eq_succ_comp (j + 1) hj (c.idx j) (c.monoStep j hj), map_to_stage_def]
    exact (c.step j hj).symm
  have heq : c.mapToStage (j + 1) hj (c.idx j + 1) (c.monoStep j hj) = q :=
    hbl.lift_unique3 hCartier2 hStepComp hq
  rw [heq]
  exact hsq

private def markedMapToStage {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.mapToStage j hj i hi

private def markedStageMap {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj

private theorem marked_map_to_stage_comp_proj {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    markedMapToStage s s' c j hj i hi ≫ s.proj i = s'.proj j ≫ g := by
  have h := c.map_to_stage_comp_proj j hj i hi
  rw [MarkedBlowupSequenceData.toPrincipalization_proj, MarkedBlowupSequenceData.toPrincipalization_proj] at h
  exact h

private theorem marked_map_to_stage_idx {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (j : ℕ) (hj : j ≤ s'.length) :
    markedMapToStage s s' c j hj (c.idx j) le_rfl = markedStageMap s s' c j hj :=
  c.map_to_stage_idx j hj

theorem terminal_ideal_and_boundary_pullback {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hI : I' = I.comap g)
    (hE : ResolutionProblem.BoundaryEquiv E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.finalMap ∧
      ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map (fun D => D.comap c.finalMap)) := by
  subst hI
  have hMarkedSpec : ∀ (j : ℕ) (hj : j ≤ s'.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ) (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ t) →
        (s.ideal a).comap (markedMapToStage s s' c j hj a (le_trans hab hb)) =
            (s.ideal b).comap (markedMapToStage s s' c j hj b hb) ∧
          ResolutionProblem.BoundaryEquiv
            ((s.boundary a).map (fun D => D.comap (markedMapToStage s s' c j hj a (le_trans hab hb))))
            ((s.boundary b).map (fun D => D.comap (markedMapToStage s s' c j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact ⟨rfl, ResolutionProblem.BoundaryEquiv.refl2 _⟩
    | succ nn ihb =>
        intro hb a hab hBelow
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          obtain ⟨hCenterTop, hMarkedEq⟩ := ihb hnb a han (fun t ht hLt17 => hBelow t ht (Nat.lt_succ_of_lt hLt17))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.length := c.idx_le_length j hj
          have hnLtLen : nn < s.length := lt_of_lt_of_le hnlt hlen
          have hCenterComapTop : (s.center nn).comap (markedMapToStage s s' c j hj nn hnb) = ⊤ := by
            have h0 := c.skipped_center_comap_eq_top j hj nn hnlt (hBelow nn han (Nat.lt_succ_self nn))
            rw [MarkedBlowupSequenceData.toPrincipalization_center] at h0
            exact h0
          have hmt : markedMapToStage s s' c j hj nn hnb
              = markedMapToStage s s' c j hj (nn + 1) hb ≫ s.map nn := by
            have h0 := c.map_to_stage_eq_succ_comp j hj nn hnlt
            rw [MarkedBlowupSequenceData.toPrincipalization_stepMap] at h0
            exact h0
          have hCenterComapTopSucc : (s.center nn).comap
              (markedMapToStage s s' c j hj (nn + 1) hb ≫ s.map nn) = ⊤ := by
            rw [← hmt]
            exact hCenterComapTop
          obtain ⟨liftMap, hLiftSpec⟩ := marked_transform_of_center_comap_top s nn hnLtLen (markedMapToStage s s' c j hj (nn + 1) hb)
            (hN (nn + 1) hnLtLen) hCenterComapTopSucc
          constructor
          · refine hCenterTop.trans ?_
            rw [hmt]
            exact liftMap
          · refine hMarkedEq.trans ?_
            rw [hmt]
            exact hLiftSpec.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact ⟨rfl, ResolutionProblem.BoundaryEquiv.refl2 _⟩
  have main : ∀ (j : ℕ) (hj : j ≤ s'.length),
      s'.ideal j = (s.ideal (c.idx j)).comap (markedStageMap s s' c j hj) ∧
        ResolutionProblem.BoundaryEquiv (s'.boundary j)
          ((s.boundary (c.idx j)).map (fun D => D.comap (markedStageMap s s' c j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        obtain ⟨r1, r2⟩ := hMarkedSpec 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.idx_ne_of_lt_initial t ht)
        have hmi : markedMapToStage s s' c 0 hj0 (c.idx 0) le_rfl = markedStageMap s s' c 0 hj0 :=
          marked_map_to_stage_idx s s' c 0 hj0
        have e1 : s'.ideal 0 = (s.ideal 0).comap (markedMapToStage s s' c 0 hj0 0 hz) := by
          rw [s'.boundary5, s.boundary5, ← s.proj_zero, ← s'.proj_zero,
            ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            marked_map_to_stage_comp_proj]
        constructor
        · refine e1.trans ?_
          rw [← hmi]
          exact r1
        · have hBoundaryProp : ResolutionProblem.BoundaryEquiv
              (E'.map (fun D => D.comap (s'.proj 0)))
              ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))) :=
            ResolutionProblem.BoundaryEquiv.map _ (by simp) hE
          have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))
              = (E.map (fun D => D.comap (s.proj 0))).map
                (fun D => D.comap (markedMapToStage s s' c 0 hj0 0 hz)) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro D _
            simp only [Function.comp_apply]
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              marked_map_to_stage_comp_proj]
          have hBoundaryZero2 : s'.boundary 0 = E'.map (fun D => D.comap (s'.proj 0)) := by
            rw [s'.boundary_zero, ← s'.proj_zero]
          have hBoundaryZero : s.boundary 0 = E.map (fun D => D.comap (s.proj 0)) := by
            rw [s.boundary_zero, ← s.proj_zero]
          rw [hBoundaryZero2]
          refine hBoundaryProp.trans ?_
          rw [hlist, ← hBoundaryZero, ← hmi]
          exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.length := hj
        have hnle : n ≤ s'.length := le_of_lt hn
        obtain ⟨hIhMap, hIndRight⟩ := ih hnle
        have hIdxLt3 : c.idx n < s.length := c.idxZero n hn
        have hIdxLt : c.idx n < c.idx (n + 1) := c.monoStep n hn
        have hCenterEq : s'.center n = (s.center (c.idx n)).comap (markedStageMap s s' c n hnle) := by
          have h0 := c.centerComap n hn
          rw [MarkedBlowupSequenceData.toPrincipalization_center, MarkedBlowupSequenceData.toPrincipalization_center] at h0
          exact h0
        have hsq : IsPullback (markedMapToStage s s' c (n + 1) hj (c.idx n + 1) hIdxLt) (s'.map n)
            (s.map (c.idx n)) (markedStageMap s s' c n hnle) := by
          have h0 := c.matched_step_is_pullback n hn
          rw [MarkedBlowupSequenceData.toPrincipalization_stepMap, MarkedBlowupSequenceData.toPrincipalization_stepMap] at h0
          exact h0
        have hw := hsq.w
        have hCenterComap : (s'.center n).comap (s'.map n)
            = ((s.center (c.idx n)).comap (s.map (c.idx n))).comap
              (markedMapToStage s s' c (n + 1) hj (c.idx n + 1) hIdxLt) := by
          rw [hCenterEq, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have hBlowupStage : isBlowup (s.map (c.idx n)) (s.center (c.idx n)) := s.stepSpec _ hIdxLt3
        have hb' : isBlowup (s'.map n) (s'.center n) := s'.stepSpec n hn
        have hCartier2 : isEffectiveCartierIdeal ((s'.center n).comap (s'.map n)) := by
          unfold SchemeGeometry.isBlowup at hb'
          exact hb'.1
        have hIdealSucc : s'.ideal (n + 1)
            = (s.ideal (c.idx n + 1)).comap
              (markedMapToStage s s' c (n + 1) hj (c.idx n + 1) hIdxLt) := by
          refine (hCartier2.pow m).mul_left_cancel2 ?_
          have h1 := s'.idealStep n hn
          have h2 := s.idealStep (c.idx n) hIdxLt3
          simp only [exceptional_ideal_eq_comap] at h1 h2
          rw [h1, hIhMap, ← Scheme.IdealSheafData.comap_comp, ← hw,
            Scheme.IdealSheafData.comap_comp, ← h2, Scheme.IdealSheafData.comap_mul,
            Scheme.IdealSheafData.comap_pow, ← hCenterComap]
        have : AlgebraicGeometry.Flat (markedStageMap s s' c n hnle) := c.flat_map n hnle
        have := hN (c.idx n + 1) hIdxLt3
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.obj (c.idx n)).IdealSheafData,
            (strictTransformIdeal (s.map (c.idx n)) (s.center (c.idx n)) D).comap
                (markedMapToStage s s' c (n + 1) hj (c.idx n + 1) hIdxLt)
              = strictTransformIdeal (s'.map n) (s'.center n) (D.comap (markedStageMap s s' c n hnle)) := by
          intro D
          rw [strictTransform_comap_flat (s.map (c.idx n))
            (markedStageMap s s' c n hnle) (s'.map n)
            (markedMapToStage s s' c (n + 1) hj (c.idx n + 1) hIdxLt) hsq
            (s.center (c.idx n)) D hBlowupStage, ← hCenterEq]
        have hBoundaryMap : ((s.boundary (c.idx n)).map (fun D => D.comap (markedStageMap s s' c n hnle))).map
              (strictTransformIdeal (s'.map n) (s'.center n)) ++ [(s'.center n).comap (s'.map n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (markedMapToStage s s' c (n + 1) hj (c.idx n + 1) hIdxLt)) := by
          rw [s.boundaryStep (c.idx n) hIdxLt3, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, exceptional_ideal_eq_comap, ← hCenterComap]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : ResolutionProblem.BoundaryEquiv (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (markedStageMap s s' c n hnle))).map
              (strictTransformIdeal (s'.map n) (s'.center n)) ++
                [(s'.center n).comap (s'.map n)]) := by
          rw [s'.boundaryStep n hn, exceptional_ideal_eq_comap]
          exact MonomialInvariant.boundary_equiv_append
            (ResolutionProblem.BoundaryEquiv.map _ (strict_transform_ideal_top _ _) hIndRight)
            (ResolutionProblem.BoundaryEquiv.refl2 _)
        obtain ⟨r1, r2⟩ := hMarkedSpec (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) hIdxLt
          (fun t ht hLt17 => c.idx_ne_between_successive n hj t (by omega) hLt17)
        have hmi :
            markedMapToStage s s' c (n + 1) hj (c.idx (n + 1)) le_rfl = markedStageMap s s' c (n + 1) hj :=
          marked_map_to_stage_idx s s' c (n + 1) hj
        constructor
        · refine hIdealSucc.trans ?_
          rw [← hmi]
          exact r1
        · refine hB1.trans ?_
          rw [hBoundaryMap, ← hmi]
          exact r2
  obtain ⟨hMainIdeal, hMainBoundary⟩ := main s'.length le_rfl
  have e1 : (s.ideal s.length).comap c.finalMap
      = (s.ideal (c.idx s'.length)).comap (markedStageMap s s' c s'.length le_rfl) :=
    comap_comp_eqToHom2 (F := s.toPrincipalization2.toBlowupSequence2.obj2) (fun n => s.ideal n) c.lenEq
      (c.map s'.length le_rfl)
  have e2 : (s.boundary s.length).map (fun D => D.comap c.finalMap)
      = (s.boundary (c.idx s'.length)).map
        (fun D => D.comap (markedStageMap s s' c s'.length le_rfl)) :=
    map_comap_comp_eqToHom2 (F := s.toPrincipalization2.toBlowupSequence2.obj2) (fun n => s.boundary n) c.lenEq
      (c.map s'.length le_rfl)
  exact ⟨hMainIdeal.trans e1.symm, boundary_equiv_of_right_eq hMainBoundary e2⟩

end ReindexedPullbackData

end SchemeGeometry

end
