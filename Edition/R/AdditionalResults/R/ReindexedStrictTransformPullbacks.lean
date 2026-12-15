/- Reading edition
Proves that flat reindexed pullbacks preserve final strict transforms by tracking omitted
blowup stages, and establishes smoothness of stage maps under smooth base change.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformAwayFromCenter
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.M.MarkedTransformsAlongReindexedPullbacks
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BlowupSequenceIsosAndBoundaryPrefixes
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem comap_eqToHom_ideal {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem smooth_of_isPullback {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem flat_fst_of_is_pullback2 {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem isPullback_of_iso_and_unique_lift {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ hmEq
    rw [← hmEq]
    simp

private theorem exists_universal_lift_of_avoid_centers {A B : Scheme.{u}} (φ : A ⟶ B) (c : BlowupSequence2 B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.obj2 i,
      ψ ≫ c.structureMap2 i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.obj2 i, ψ ≫ c.structureMap2 i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.obj2 i), u ≫ c.structureMap2 i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.structureMap2 0) := by
      rw [BlowupSequence2.stage_map_zero]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.structureMap2 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have hmLt : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m hmLt ψ hψ
    have hbl : isBlowup (c.stepMap2 m) (c.center m) := c.step_center_spec m hmLt
    have hCenterProp2 : isEffectiveCartierIdeal ((c.center m).comap ψ) := by
      rw [htop]
      exact isCartier_top _
    have h2 : c.stepMap2 m ≫ c.structureMap2 m = c.structureMap2 (m + 1) := by
      rw [BlowupSequence2.step_eq_transition]
      exact c.transition_comp_structure_map _
    refine ⟨hbl.lift ψ hCenterProp2, ?_, ?_⟩
    · have h1 : hbl.lift ψ hCenterProp2 ≫ c.stepMap2 m = ψ := hbl.lift_comp2 ψ hCenterProp2
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have hFactor : u ≫ c.stepMap2 m = v ≫ ψ := by
        refine hu T v (u ≫ c.stepMap2 m) ?_
        rw [Category.assoc, h2]
        exact h
      have hCenterProp : isEffectiveCartierIdeal ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact isCartier_comap_top v
      refine hbl.lift_unique3 hCenterProp hFactor ?_
      rw [Category.assoc, hbl.lift_comp2 ψ hCenterProp2]

private theorem comap_strict_transform_omitted_step {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence2 X'}
    {t : BlowupSequence2 X} (c : ReindexedPullbackData φ t' t)
    (K : ∀ i : ℕ, (t.obj2 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj2 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransformIdeal (t.stepMap2 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (hGapIdx : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.obj2 j).IdealSheafData)
    (h : L = (K i).comap (c.mapToStage j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.mapToStage j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.idx_le_length j hj)
  have : AlgebraicGeometry.IsNoetherian (t.obj2 (i + 1)) := hN (i + 1) hilt
  have hComapTop : ((t.center i).comap (t.stepMap2 i)).comap (c.mapToStage j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.map_to_stage_eq_succ_comp j hj i hi]
    exact c.skipped_center_comap_eq_top j hj i hi hGapIdx
  rw [h, hrec i hilt,
    SchemeGeometry.comap_strict_transform_of_center_top (t.stepMap2 i) (t.center i) (K i)
      (c.mapToStage j hj (i + 1) hi) hComapTop,
    ← Scheme.IdealSheafData.comap_comp, ← c.map_to_stage_eq_succ_comp j hj i hi]

private theorem comap_eq_across_omitted_stages {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence2 X'}
    {t : BlowupSequence2 X} (c : ReindexedPullbackData φ t' t)
    (K : ∀ i : ℕ, (t.obj2 i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj2 i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransformIdeal (t.stepMap2 i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.obj2 j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (hGapIdx : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.mapToStage j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.mapToStage j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have hpLt : p < c.idx j := hi
    exact comap_strict_transform_omitted_step c K hN hrec j hj p hpLt (hGapIdx p hp hpLt) L (ih (le_of_lt hpLt))

private theorem strict_transform_comap_succ {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence2 X'}
    {t : BlowupSequence2 X} (c : ReindexedPullbackData φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.obj2 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.obj2 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj2 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.obj2 j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransformIdeal (t.stepMap2 i) (t.center i) (K i))
    (hRecurrence2 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = strictTransformIdeal (t'.stepMap2 j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have hIdxLt3 : c.idx j < t.length := c.idxZero j hj
  have : AlgebraicGeometry.IsNoetherian (t.obj2 (c.idx j + 1)) := hN (c.idx j + 1) hIdxLt3
  have : AlgebraicGeometry.IsNoetherian (t'.obj2 (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map j (le_of_lt hj)
  have hsq := c.matched_step_is_pullback j hj
  have key := SchemeGeometry.strictTransform_comap_flat
    (t.stepMap2 (c.idx j)) (c.map j (le_of_lt hj)) (t'.stepMap2 j)
    (c.mapToStage (j + 1) hj (c.idx j + 1) (c.monoStep j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.step_center_spec (c.idx j) hIdxLt3)
  have e1 : K (c.idx j + 1)
      = strictTransformIdeal (t.stepMap2 (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) hIdxLt3
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.mapToStage (j + 1) hj (c.idx j + 1) (c.monoStep j hj)) := by
    rw [hRecurrence2 j hj, e1, key, h, c.centerComap j hj]
  have hGapIdx : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.idx_ne_between_successive j hj i h1 h2
  have hfin := comap_eq_across_omitted_stages c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.monoStep j hj) hGapIdx e2 (c.idx (j + 1)) (c.monoStep j hj) le_rfl
  rw [c.map_to_stage_idx (j + 1) hj] at hfin
  exact hfin

private theorem terminal_strict_transform_comap {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSequence2 X'}
    {t : BlowupSequence2 X} (c : ReindexedPullbackData φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.obj2 i).IdealSheafData) (K' : ∀ j : ℕ, (t'.obj2 j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj2 i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.obj2 j))
    (hResidualZero : K' 0 = (K 0).comap (c.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransformIdeal (t.stepMap2 i) (t.center i) (K i))
    (hRecurrence2 : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = strictTransformIdeal (t'.stepMap2 j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.finalMap := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hGapIdx : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.idx_ne_of_lt_initial i h2
      have hfin := comap_eq_across_omitted_stages c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) hGapIdx hResidualZero
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.map_to_stage_idx 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact strict_transform_comap_succ c K K' hN hN' hrec hRecurrence2 m hj (ih (Nat.le_of_lt hj))
  have hMainLen := main t'.length le_rfl
  have hMapEq : c.finalMap = c.map t'.length le_rfl ≫ eqToHom (congrArg t.obj2 c.lenEq) := rfl
  rw [hMainLen, hMapEq, Scheme.IdealSheafData.comap_comp, comap_eqToHom_ideal]
  exact c.lenEq

namespace ReindexedPullbackData

section ChartDerivations

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem smooth_stage_map2 {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  smooth_of_isPullback (c.isPullback j hj)

theorem smooth_final_map {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.finalMap :=
  smooth_of_isPullback c.is_pullback_final_map

theorem flat_terminal_component {s' : BlowupSequence2 X'} {s : BlowupSequence2 X} (c : ReindexedPullbackData φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.finalMap :=
  flat_fst_of_is_pullback2 c.is_pullback_final_map

end ChartDerivations

section StepBounds

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev StageIdealPullback {S : MarkedBlowupSequence p I m E} {S' : MarkedBlowupSequence q I' m E'}
    (c : ReindexedPullbackData g S'.toBlowupSequence2 S.toBlowupSequence2)
    (K : ∀ i : ℕ, (S.obj2 i).IdealSheafData) (K' : ∀ j : ℕ, (S'.obj2 j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.mapToStage j hj i hi)

theorem marked_terminal_strict_transform_comap {s : MarkedBlowupSequenceData p I m E} {s' : MarkedBlowupSequenceData q I' m E'}
    (d : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (hResidualZero : K' 0 = (K 0).comap (d.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = strictTransformIdeal (s.map i) (s.center i) (K i))
    (hRecurrence2 : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = strictTransformIdeal (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.finalMap := by
  refine terminal_strict_transform_comap d K K' ?_ ?_ hResidualZero ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [MarkedBlowupSequenceData.toPrincipalization_stepMap, MarkedBlowupSequenceData.toPrincipalization_center]
    exact hrec i hi
  · intro j hj
    rw [MarkedBlowupSequenceData.toPrincipalization_stepMap, MarkedBlowupSequenceData.toPrincipalization_center]
    exact hRecurrence2 j hj

end StepBounds

end ReindexedPullbackData

theorem reindexed_pullback_of_zero_length {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : BlowupSequence2 A) (c : BlowupSequence2 B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.obj2 i,
      ψ ≫ c.structureMap2 i = φ → (c.center i).comap ψ = ⊤) :
    isPullbackAfterOmittingEmptyCenters φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := exists_universal_lift_of_avoid_centers φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine ReindexedPullbackData.is_reindexed_pullback
    { idx := fun _ => c.length
      map := fun j _ => n.structureMap2 j ≫ ψ
      lenEq := rfl
      idxZero := fun j hj => absurd hj (hlt j)
      monoStep := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      centerComap := fun j hj => absurd hj (hlt j)
      center_ne_top := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.structureMap2 0) := by
      rw [BlowupSequence2.stage_map_zero]
      infer_instance
    exact isPullback_of_iso_and_unique_lift (n.structureMap2 0) ψ (c.structureMap2 c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨psiLift, hStepProp, hPsiComp4⟩ := exists_universal_lift_of_avoid_centers φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap psiLift = ⊤ := hinv i hi psiLift hStepProp
    obtain ⟨w, hw1, hwMap⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.structureMap2 i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.structureMap2 i) φ
        = Limits.pullback.snd (c.structureMap2 i) φ ≫ psiLift :=
      hPsiComp4 _ (Limits.pullback.snd (c.structureMap2 i) φ) (Limits.pullback.fst (c.structureMap2 i) φ)
        Limits.pullback.condition
    have hza : psiLift.base ((Limits.pullback.snd (c.structureMap2 i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.structureMap2 i) φ ≫ psiLift).base w
        = (Limits.pullback.fst (c.structureMap2 i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ orderAt ((c.center i).comap psiLift)
        ((Limits.pullback.snd (c.structureMap2 i) φ).base w) := by
      refine le_trans ?_ (order_at_le_order_at_comap psiLift (c.center i) _)
      show (1 : ℕ∞) ≤ orderAt (c.center i) (psiLift.base _)
      rw [hza]
      exact (one_le_order_at_iff_mem_support _ _).2 hz
    rw [htop, order_at_top] at key
    simp at key

namespace CoordinateCoverResolution

theorem final_transform_comap {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (d : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (hResidualZero : transformAt s' (H.comap g) 0 =
      (transformAt s H 0).comap (d.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      transformAt s H (i + 1) =
        strictTransformIdeal (s.map i) (s.center i) (transformAt s H i))
    (hRecurrence2 : ∀ j : ℕ, j < s'.length →
      transformAt s' (H.comap g) (j + 1) =
        strictTransformIdeal (s'.map j) (s'.center j) (transformAt s' (H.comap g) j))
    (htop : finalTransform s H = transformAt s H s.length)
    (hFinalEq2 : finalTransform s' (H.comap g) = transformAt s' (H.comap g) s'.length) :
    finalTransform s' (H.comap g) = (finalTransform s H).comap d.finalMap := by
  rw [htop, hFinalEq2]
  exact ReindexedPullbackData.marked_terminal_strict_transform_comap d (transformAt s H)
    (transformAt s' (H.comap g)) hN hN' hResidualZero hrec hRecurrence2

end CoordinateCoverResolution

end SchemeGeometry
