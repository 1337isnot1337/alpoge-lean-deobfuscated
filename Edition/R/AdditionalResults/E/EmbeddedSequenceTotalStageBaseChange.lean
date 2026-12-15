/- Reading edition
Combines pullbacks of strict transforms and accumulated dropped subschemes to construct
flat base change maps on total stages, accounting for skipped indices.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.E.EmbeddedSequenceFlatBaseChange
import R.AdditionalResults.D.DroppedSubschemesUnderEmbeddedBaseChange
import R.AdditionalResults.S.SchemeCoproductPullbackSquares
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.E.EmbeddedSequenceStageMaps
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

namespace EmbeddedSequenceData

theorem droppedToAccum_inl_accumCompose (S : EmbeddedSequenceData k Y hDimY) (s a b : ℕ)
    (hsa : s < a) (hab : a + 1 ≤ b) :
    S.droppedToAccum s a hsa ≫ S.accumInl a ≫ S.accumCompose hab =
      S.droppedToAccum s b (lt_of_lt_of_le hsa (le_trans (Nat.le_succ a) hab)) := by
  rw [← Category.assoc, ← S.droppedToAccum_succ s a hsa, S.droppedToAccum_accumCompose]

theorem accumInr_accumCompose (S : EmbeddedSequenceData k Y hDimY) (a b : ℕ) (hab : a + 1 ≤ b) :
    S.accumInr a ≫ S.accumCompose hab =
      S.droppedToAccum a b (lt_of_lt_of_le (Nat.lt_succ_self a) hab) := by
  rw [← S.droppedToAccum_self a, S.droppedToAccum_accumCompose]

def droppedAccumToY (S : EmbeddedSequenceData k Y hDimY) (h : S.totalStepsAreBlowups) (i : ℕ) :
    S.droppedAccum i ⟶ Y :=
  (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) ≫ (S.inducedSequence h).structureMap2 i

theorem droppedToAccum_droppedAccumToY (S : EmbeddedSequenceData k Y hDimY) (h : S.totalStepsAreBlowups) (s i : ℕ)
    (hs : s < i) :
    S.droppedToAccum s i hs ≫ S.droppedAccumToY h i = S.droppedInclusion s ≫ S.strictToY s :=
  droppedToAccum_inducedMap S h s i hs

theorem coprod_desc_eq_inducedStageToY (S : EmbeddedSequenceData k Y hDimY) (h : S.totalStepsAreBlowups) (i : ℕ) :
    coprod.desc (S.strictToY i) (S.droppedAccumToY h i) = (S.inducedSequence h).structureMap2 i := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (inl_inducedMap S h i).symm
  · rw [coprod.inr_desc]
    rfl

end EmbeddedSequenceData

namespace EmbeddedSequenceBaseChange

variable {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {hOrthPrime : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType hOrthPrime]
  {S : EmbeddedSequenceData k Y hDimY} {S' : EmbeddedSequenceData k' Y' hOrthPrime}

theorem flat_targetMap (F : EmbeddedSequenceBaseChange S S') : AlgebraicGeometry.Flat F.baseMap8 := by
  have hg : AlgebraicGeometry.Flat F.baseMap2 := F.flat2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback F.pullbackSquare.flip hg

theorem reindex_add_one_le (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j < S'.length3) :
    F.reindex j + 1 ≤ F.reindex (j + 1) :=
  F.reindexSuccLe j hj

theorem reindex_lt_of_lt (F : EmbeddedSequenceBaseChange S S') {s j : ℕ} (hsj : s < j)
    (hj : j ≤ S'.length3) : F.reindex s < F.reindex j :=
  F.reindex_strict_mono hsj hj

private theorem reindex_le_succ (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j + 1 ≤ S'.length3) :
    F.reindex j ≤ F.reindex (j + 1) :=
  (F.reindexSuccLe j (by omega)).le

private theorem reindex_lt_succ (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j + 1 ≤ S'.length3) :
    F.reindex j < F.reindex (j + 1) :=
  F.reindexSuccLe j (by omega)

theorem strictMap_strictToY (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    F.strictMap j hj ≫ S.strictToY (F.reindex j) = S'.strictToY j ≫ F.baseMap8 := by
  have : CategoryTheory.Mono S.emb := inferInstance
  have key : (F.strictMap j hj ≫ S.strictToY (F.reindex j)) ≫ S.emb
      = (S'.strictToY j ≫ F.baseMap8) ≫ S.emb := by
    calc (F.strictMap j hj ≫ S.strictToY (F.reindex j)) ≫ S.emb
        = F.strictMap j hj ≫ (S.strictToY (F.reindex j) ≫ S.emb) := Category.assoc _ _ _
      _ = F.strictMap j hj ≫
            (S.strictInclusion (F.reindex j) ≫ S.blowupSequence.structureMap2 (F.reindex j)) := by
            rw [S.strictToY_emb (F.reindex j)]
      _ = (F.strictMap j hj ≫ S.strictInclusion (F.reindex j)) ≫
            S.blowupSequence.structureMap2 (F.reindex j) := (Category.assoc _ _ _).symm
      _ = (S'.strictInclusion j ≫ F.stageMap j hj) ≫ S.blowupSequence.structureMap2 (F.reindex j) := by
            rw [F.strict_map_comp_inclusion j hj]
      _ = S'.strictInclusion j ≫ (F.stageMap j hj ≫ S.blowupSequence.structureMap2 (F.reindex j)) :=
            Category.assoc _ _ _
      _ = S'.strictInclusion j ≫ (S'.blowupSequence.structureMap2 j ≫ F.baseMap2) := by
            rw [(F.stagePullback j hj).w]
      _ = (S'.strictInclusion j ≫ S'.blowupSequence.structureMap2 j) ≫ F.baseMap2 :=
            (Category.assoc _ _ _).symm
      _ = (S'.strictToY j ≫ S'.emb) ≫ F.baseMap2 := by rw [S'.strictToY_emb j]
      _ = S'.strictToY j ≫ (S'.emb ≫ F.baseMap2) := Category.assoc _ _ _
      _ = S'.strictToY j ≫ (F.baseMap8 ≫ S.emb) := by rw [F.pullbackSquare.w]
      _ = (S'.strictToY j ≫ F.baseMap8) ≫ S.emb := (Category.assoc _ _ _).symm
  exact (cancel_mono S.emb).mp key

theorem isPullback_strictMap (F : EmbeddedSequenceBaseChange S S') (j : ℕ) (hj : j ≤ S'.length3) :
    IsPullback (F.strictMap j hj) (S'.strictToY j) (S.strictToY (F.reindex j))
      F.baseMap8 := by
  have h1 := (F.strict_map_is_pullback j hj).paste_vert (F.stagePullback j hj)
  have h2 : IsPullback (F.strictMap j hj) (S'.strictToY j ≫ S'.emb)
      (S.strictToY (F.reindex j) ≫ S.emb) F.baseMap2 := by
    rw [S'.strictToY_emb j, S.strictToY_emb (F.reindex j)]
    exact h1
  exact h2.of_bot (F.strictMap_strictToY j hj) F.pullbackSquare

theorem isEmpty_of_skipped_dropped (F : EmbeddedSequenceBaseChange S S') (s : ℕ) (hs : s < S.length3)
    (hReindexAvoid : ∀ j, j < S'.length3 → F.reindex j ≠ s) (Q : Scheme.{u}) (q : Q ⟶ S.droppedSubscheme s)
    (p : Q ⟶ Y') (hcomm : q ≫ S.droppedInclusion s ≫ S.strictToY s = p ≫ F.baseMap8) :
    IsEmpty ↥Q := by
  refine F.is_empty_over_skipped_dropped_stage s hs hReindexAvoid Q q (p ≫ S'.emb) ?_
  calc q ≫ S.droppedInclusion s ≫ S.strictInclusion s ≫ S.blowupSequence.structureMap2 s
      = q ≫ S.droppedInclusion s ≫ S.strictToY s ≫ S.emb := by rw [S.strictToY_emb s]
    _ = (q ≫ S.droppedInclusion s ≫ S.strictToY s) ≫ S.emb := by simp only [Category.assoc]
    _ = (p ≫ F.baseMap8) ≫ S.emb := by rw [hcomm]
    _ = p ≫ (F.baseMap8 ≫ S.emb) := Category.assoc _ _ _
    _ = p ≫ (S'.emb ≫ F.baseMap2) := by rw [F.pullbackSquare.w]
    _ = (p ≫ S'.emb) ≫ F.baseMap2 := (Category.assoc _ _ _).symm

private theorem isEmpty_of_hom_to_initial {P : Scheme.{u}}
    (f : P ⟶ ⊥_ Scheme.{u}) : IsEmpty ↥P :=
  Function.isEmpty f.base

private theorem droppedAccumToY_succ (T : EmbeddedSequenceData k Y hDimY)
    (hT : T.totalStepsAreBlowups) (i : ℕ) :
    T.droppedAccumToY hT (i + 1) =
      coprod.desc (T.droppedAccumToY hT i) (T.droppedInclusion i ≫ T.strictToY i) := by
  have hl : T.accumInl i ≫ T.droppedAccumToY hT (i + 1) = T.droppedAccumToY hT i := by
    refine T.accum_hom_ext i ?_
    intro s hs
    calc T.droppedToAccum s i hs ≫ T.accumInl i ≫ T.droppedAccumToY hT (i + 1)
        = (T.droppedToAccum s i hs ≫ T.accumInl i) ≫ T.droppedAccumToY hT (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = T.droppedToAccum s (i + 1) (Nat.lt_succ_of_lt hs) ≫ T.droppedAccumToY hT (i + 1) := by
          rw [T.droppedToAccum_succ s i hs]
      _ = T.droppedInclusion s ≫ T.strictToY s :=
          T.droppedToAccum_droppedAccumToY hT s (i + 1) (Nat.lt_succ_of_lt hs)
      _ = T.droppedToAccum s i hs ≫ T.droppedAccumToY hT i :=
          (T.droppedToAccum_droppedAccumToY hT s i hs).symm
  have hr : T.accumInr i ≫ T.droppedAccumToY hT (i + 1) = T.droppedInclusion i ≫ T.strictToY i := by
    calc T.accumInr i ≫ T.droppedAccumToY hT (i + 1)
        = T.droppedToAccum i (i + 1) (Nat.lt_succ_self i) ≫ T.droppedAccumToY hT (i + 1) := by
          rw [T.droppedToAccum_self i]
      _ = T.droppedInclusion i ≫ T.strictToY i :=
          T.droppedToAccum_droppedAccumToY hT i (i + 1) (Nat.lt_succ_self i)
  refine T.accum_succ_hom_ext i ?_ ?_
  · exact hl.trans (coprod.inl_desc _ _).symm
  · exact hr.trans (coprod.inr_desc _ _).symm

private theorem isEmpty_skipped_accum_induction (F : EmbeddedSequenceBaseChange S S')
    (h : S.totalStepsAreBlowups) :
    ∀ (i : ℕ), (∀ s, s < i → s < S.length3) →
      (∀ s, s < i → ∀ j, j < S'.length3 → F.reindex j ≠ s) →
      ∀ (P : Scheme.{u}) (q : P ⟶ S.droppedAccum i) (p : P ⟶ Y'),
        q ≫ S.droppedAccumToY h i = p ≫ F.baseMap8 → IsEmpty ↥P := by
  intro i
  induction i with
  | zero =>
      intro _ _ P q _ _
      exact isEmpty_of_hom_to_initial q
  | succ n ih =>
      intro hlt hReindexAvoid P q p hcomm
      have h1 : IsPullback (initial.to (S.droppedAccum n)) (initial.to Y')
          (S.droppedAccumToY h n) F.baseMap8 :=
        is_pullback_initial_of_empty_cones (S.droppedAccumToY h n) F.baseMap8
          (fun Q a b hab =>
            ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
              (fun s hs => hReindexAvoid s (Nat.lt_succ_of_lt hs)) Q a b hab)
      have h2 : IsPullback (initial.to (S.droppedSubscheme n)) (initial.to Y')
          (S.droppedInclusion n ≫ S.strictToY n) F.baseMap8 :=
        is_pullback_initial_of_empty_cones (S.droppedInclusion n ≫ S.strictToY n) F.baseMap8
          (fun Q c d hcd =>
            F.isEmpty_of_skipped_dropped n (hlt n (Nat.lt_succ_self n))
              (hReindexAvoid n (Nat.lt_succ_self n)) Q c d hcd)
      have h3 := is_pullback_coprod_map (initial.to (S.droppedAccum n))
        (initial.to (S.droppedSubscheme n)) (initial.to Y') (initial.to Y')
        (S.droppedAccumToY h n) (S.droppedInclusion n ≫ S.strictToY n) F.baseMap8 h1 h2
      have hcomm' : q ≫ coprod.desc (S.droppedAccumToY h n) (S.droppedInclusion n ≫ S.strictToY n)
          = p ≫ F.baseMap8 :=
        (congrArg (fun t : S.droppedAccum (n + 1) ⟶ Y => q ≫ t)
          (droppedAccumToY_succ S h n)).symm.trans hcomm
      exact isEmpty_of_hom_to_initial
        (h3.lift q p hcomm' ≫ coprod.desc (𝟙 (⊥_ Scheme.{u})) (𝟙 (⊥_ Scheme.{u})))

theorem isEmpty_of_skipped_droppedAccum (F : EmbeddedSequenceBaseChange S S') (h : S.totalStepsAreBlowups)
    (i : ℕ) (hlt : ∀ s, s < i → s < S.length3)
    (hReindexAvoid : ∀ s, s < i → ∀ j, j < S'.length3 → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.droppedAccum i) (p : P ⟶ Y')
    (hcomm : q ≫ S.droppedAccumToY h i = p ≫ F.baseMap8) : IsEmpty ↥P :=
  isEmpty_skipped_accum_induction F h i hlt hReindexAvoid P q p hcomm

theorem isPullback_accumCompose_of_skipped (F : EmbeddedSequenceBaseChange S S') (h : S.totalStepsAreBlowups)
    {a b : ℕ} (hab : a ≤ b) (hlt : ∀ s, a ≤ s → s < b → s < S.length3)
    (hReindexAvoid : ∀ s, a ≤ s → s < b → ∀ j, j < S'.length3 → F.reindex j ≠ s) {P : Scheme.{u}}
    (q : P ⟶ S.droppedAccum a) (p : P ⟶ Y')
    (hsq : IsPullback q p (S.droppedAccumToY h a) F.baseMap8) :
    IsPullback (q ≫ S.accumCompose hab) p (S.droppedAccumToY h b) F.baseMap8 := by
  have main : ∀ (c : ℕ) (hac : a ≤ c),
      (∀ s, a ≤ s → s < c → s < S.length3) →
      (∀ s, a ≤ s → s < c → ∀ j, j < S'.length3 → F.reindex j ≠ s) →
      IsPullback (q ≫ S.accumCompose hac) p (S.droppedAccumToY h c) F.baseMap8 := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ _
        have hAccumRefl : S.accumCompose (Nat.le_refl a) = 𝟙 (S.droppedAccum a) := S.accumCompose_refl a
        have hPullback5 : IsPullback (q ≫ S.accumCompose (Nat.le_refl a)) p
            (S.droppedAccumToY h a) F.baseMap8 := by
          rw [hAccumRefl, Category.comp_id]
          exact hsq
        exact hPullback5
    | succ c hac ih =>
        intro hPull hReindexAvoid2
        have ih' := ih (fun s h1 h2 => hPull s h1 (Nat.lt_succ_of_lt h2))
          (fun s h1 h2 => hReindexAvoid2 s h1 (Nat.lt_succ_of_lt h2))
        have hc : c < S.length3 := hPull c hac (Nat.lt_succ_self c)
        have hsk : ∀ j, j < S'.length3 → F.reindex j ≠ c := hReindexAvoid2 c hac (Nat.lt_succ_self c)
        have hF : ∀ (Q : Scheme.{u}) (cc : Q ⟶ S.droppedSubscheme c) (d : Q ⟶ Y'),
            cc ≫ S.droppedInclusion c ≫ S.strictToY c = d ≫ F.baseMap8 → IsEmpty Q :=
          fun Q cc d hcomm => F.isEmpty_of_skipped_dropped c hc hsk Q cc d hcomm
        have hinl : S.accumInl c ≫ S.droppedAccumToY h (c + 1) = S.droppedAccumToY h c := by
          show S.accumInl c ≫ (coprod.inr : S.droppedAccum (c + 1) ⟶ S.totalStage (c + 1)) ≫
              (S.inducedSequence h).structureMap2 (c + 1) = S.droppedAccumToY h c
          rw [BlowupSequence2.stage_map_succ, inducedSequence_step]
          exact S.accumInl_totalStep_assoc c ((S.inducedSequence h).structureMap2 c)
        have hinr : S.accumInr c ≫ S.droppedAccumToY h (c + 1) =
            S.droppedInclusion c ≫ S.strictToY c := by
          have hStep := S.droppedToAccum_droppedAccumToY h c (c + 1) (Nat.lt_succ_self c)
          rw [S.droppedToAccum_self c] at hStep
          exact hStep
        have hdesc : (coprod.desc (S.droppedAccumToY h c) (S.droppedInclusion c ≫ S.strictToY c) :
            S.droppedAccum c ⨿ S.droppedSubscheme c ⟶ Y) = S.droppedAccumToY h (c + 1) := by
          apply coprod.hom_ext
          · rw [coprod.inl_desc]
            exact hinl.symm
          · rw [coprod.inr_desc]
            exact hinr.symm
        have hPullback : IsPullback ((q ≫ S.accumCompose hac) ≫ S.accumInl c) p
            (S.droppedAccumToY h (c + 1)) F.baseMap8 := by
          have hFlat := is_pullback_inl_of_empty_right (q ≫ S.accumCompose hac) p
            (S.droppedAccumToY h c) F.baseMap8 (S.droppedInclusion c ≫ S.strictToY c) ih' hF
          rw [hdesc] at hFlat
          exact hFlat
        have hAccumSucc : S.accumCompose (Nat.le_succ_of_le hac) = S.accumCompose hac ≫ S.accumInl c :=
          S.accumCompose_succ hac
        have final : IsPullback (q ≫ S.accumCompose (Nat.le_succ_of_le hac)) p
            (S.droppedAccumToY h (c + 1)) F.baseMap8 := by
          rw [hAccumSucc, ← Category.assoc]
          exact hPullback
        exact final
  exact main b hab hlt hReindexAvoid

theorem isPullback_droppedMap_toY (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length3) :
    IsPullback (F.droppedMap j hj) (S'.droppedInclusion j ≫ S'.strictToY j)
      (S.droppedInclusion (F.reindex j) ≫ S.strictToY (F.reindex j)) F.baseMap8 :=
  (F.dropped_map_is_pullback j hj).paste_vert (F.isPullback_strictMap j hj.le)

def droppedAccumMap (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ), j ≤ S'.length3 → (S'.droppedAccum j ⟶ S.droppedAccum (F.reindex j))
  | 0, _ => eqToHom S'.droppedAccum_zero ≫ initial.to (S.droppedAccum (F.reindex 0))
  | (j + 1), hj =>
      eqToHom (S'.droppedAccum_succ j) ≫
        coprod.desc
          (droppedAccumMap F j (Nat.le_of_succ_le hj) ≫ S.accumCompose (F.reindex_le_succ j hj))
          (F.droppedMap j (by omega) ≫
            S.droppedToAccum (F.reindex j) (F.reindex (j + 1)) (F.reindex_lt_succ j hj))

private theorem droppedAccumMap_succ (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.length3) :
    F.droppedAccumMap (n + 1) hj =
      coprod.desc
        (F.droppedAccumMap n (Nat.le_of_succ_le hj) ≫ S.accumCompose (F.reindex_le_succ n hj))
        (F.droppedMap n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
          S.droppedToAccum (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ n hj)) := by
  have h0 : F.droppedAccumMap (n + 1) hj =
      eqToHom (S'.droppedAccum_succ n) ≫
        coprod.desc
          (F.droppedAccumMap n (Nat.le_of_succ_le hj) ≫ S.accumCompose (F.reindex_le_succ n hj))
          (F.droppedMap n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
            S.droppedToAccum (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ n hj)) := rfl
  have hEqRefl : eqToHom (S'.droppedAccum_succ n) = 𝟙 (S'.droppedAccum (n + 1)) := eqToHom_refl _ _
  rw [h0, hEqRefl]
  exact Category.id_comp _

private theorem accumInl_droppedAccumMap (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.length3) :
    S'.accumInl n ≫ F.droppedAccumMap (n + 1) hj =
      F.droppedAccumMap n (Nat.le_of_succ_le hj) ≫ S.accumCompose (F.reindex_le_succ n hj) := by
  rw [droppedAccumMap_succ F n hj]
  exact coprod.inl_desc _ _

private theorem accumInr_droppedAccumMap (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.length3) :
    S'.accumInr n ≫ F.droppedAccumMap (n + 1) hj =
      F.droppedMap n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
        S.droppedToAccum (F.reindex n) (F.reindex (n + 1)) (F.reindex_lt_succ n hj) := by
  rw [droppedAccumMap_succ F n hj]
  exact coprod.inr_desc _ _

private theorem droppedToAccum_map_induction (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ) (hj : j ≤ S'.length3) (s : ℕ) (hs : s < j),
      S'.droppedToAccum s j hs ≫ F.droppedAccumMap j hj =
        F.droppedMap s (lt_of_lt_of_le hs hj) ≫
          S.droppedToAccum (F.reindex s) (F.reindex j) (F.reindex_lt_of_lt hs hj) := by
  intro j
  induction j with
  | zero =>
      intro hj s hs
      exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
      intro hj s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [S'.droppedToAccum_succ s n hlt, Category.assoc,
          accumInl_droppedAccumMap F n hj, ← Category.assoc,
          ih (Nat.le_of_succ_le hj) s hlt, Category.assoc, S.droppedToAccum_accumCompose]
      · subst heq
        rw [S'.droppedToAccum_self s, accumInr_droppedAccumMap F s hj]

theorem droppedToAccum_droppedAccumMap (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.length3)
    (s : ℕ) (hs : s < j) :
    S'.droppedToAccum s j hs ≫ F.droppedAccumMap j hj =
      F.droppedMap s (lt_of_lt_of_le hs hj) ≫
        S.droppedToAccum (F.reindex s) (F.reindex j) (F.reindex_lt_of_lt hs hj) :=
  droppedToAccum_map_induction F j hj s hs

private theorem coprod_inl_accumCompose (T : EmbeddedSequenceData k Y hDimY) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inl : T.droppedAccum c ⟶ T.droppedAccum c ⨿ T.droppedSubscheme c) ≫ T.accumCompose hcb =
      T.accumCompose (Nat.le_of_succ_le hcb) := by
  refine T.accum_hom_ext c (fun s hs => ?_)
  have h1 := T.droppedToAccum_inl_accumCompose s c b hs hcb
  have h2 := T.droppedToAccum_accumCompose hs (Nat.le_of_succ_le hcb)
  exact h1.trans h2.symm

private theorem coprod_inr_accumCompose (T : EmbeddedSequenceData k Y hDimY) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inr : T.droppedSubscheme c ⟶ T.droppedAccum c ⨿ T.droppedSubscheme c) ≫ T.accumCompose hcb =
      T.droppedToAccum c b hcb :=
  T.accumInr_accumCompose c b hcb

private theorem isPullback_congr_fst {P X Z W : Scheme.{u}} {f f' : P ⟶ X} {g : P ⟶ Z}
    {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hp : IsPullback f' g q u) : IsPullback f g q u := by
  subst hf
  exact hp

private theorem isPullback_congr_fst_snd {P X Z W : Scheme.{u}} {f f' : P ⟶ X}
    {g g' : P ⟶ Z} {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hg : g = g')
    (hp : IsPullback f' g' q u) : IsPullback f g q u := by
  subst hf
  subst hg
  exact hp

private theorem isPullback_congr_vertical {P X Z W : Scheme.{u}} {f : P ⟶ X} {g g' : P ⟶ Z}
    {q q' : X ⟶ W} {u : Z ⟶ W} (hg : g = g') (hq : q = q')
    (hp : IsPullback f g' q' u) : IsPullback f g q u := by
  subst hg
  subst hq
  exact hp

theorem isPullback_droppedAccumMap (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups) (j : ℕ) (hj : j ≤ S'.length3) :
    IsPullback (F.droppedAccumMap j hj) (S'.droppedAccumToY h' j)
      (S.droppedAccumToY h (F.reindex j)) F.baseMap8 := by
  have main : ∀ (m : ℕ) (hm : m ≤ S'.length3),
      IsPullback (F.droppedAccumMap m hm) (S'.droppedAccumToY h' m)
        (S.droppedAccumToY h (F.reindex m)) F.baseMap8 := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hI : IsInitial (S'.droppedAccum 0) := initialIsInitial
        have hlen : F.reindex 0 ≤ S.length3 := F.reindex_le_length (Nat.zero_le S'.length3)
        have hempty : ∀ (P : Scheme.{u}) (a : P ⟶ S.droppedAccum (F.reindex 0)) (b : P ⟶ Y'),
            a ≫ S.droppedAccumToY h (F.reindex 0) = b ≫ F.baseMap8 → IsEmpty ↥P := by
          intro P a b hcomm
          exact F.isEmpty_of_skipped_droppedAccum h (F.reindex 0)
            (fun s hs => lt_of_lt_of_le hs hlen)
            (fun s hs j' hj' => F.reindex_ne_of_lt_first s hs j' hj') P a b hcomm
        have hpb :=
          is_pullback_initial_of_empty_cones (S.droppedAccumToY h (F.reindex 0)) F.baseMap8 hempty
        have e1 : F.droppedAccumMap 0 hm = initial.to (S.droppedAccum (F.reindex 0)) :=
          hI.hom_ext _ _
        have e2 : S'.droppedAccumToY h' 0 = initial.to Y' := hI.hom_ext _ _
        exact isPullback_congr_fst_snd e1 e2 hpb
    | succ n ih =>
        intro hm
        have hn : n ≤ S'.length3 := Nat.le_of_succ_le hm
        have hnlt : n < S'.length3 := hm
        have hab : F.reindex n + 1 ≤ F.reindex (n + 1) := F.reindexSuccLe n hnlt
        have hlen : F.reindex (n + 1) ≤ S.length3 := F.reindex_le_length hm
        have hcop := is_pullback_coprod_map (F.droppedAccumMap n hn)
          (F.droppedMap n hnlt) (S'.droppedAccumToY h' n) (S'.droppedInclusion n ≫ S'.strictToY n)
          (S.droppedAccumToY h (F.reindex n))
          (S.droppedInclusion (F.reindex n) ≫ S.strictToY (F.reindex n)) F.baseMap8 (ih hn)
          (F.isPullback_droppedMap_toY n hnlt)
        have hCoprodPullback : IsPullback
            (coprod.map (F.droppedAccumMap n hn) (F.droppedMap n hnlt))
            (S'.droppedAccumToY h' (n + 1)) (S.droppedAccumToY h (F.reindex n + 1)) F.baseMap8 :=
          isPullback_congr_vertical (droppedAccumToY_succ S' h' n)
            (droppedAccumToY_succ S h (F.reindex n)) hcop
        have hRestrict := F.isPullback_accumCompose_of_skipped h hab
          (fun s _ hLtLen => lt_of_lt_of_le hLtLen hlen)
          (fun s hs1 hLtLen j' hj' => F.reindex_ne_of_between n hnlt s (by omega) hLtLen j' hj')
          (coprod.map (F.droppedAccumMap n hn) (F.droppedMap n hnlt))
          (S'.droppedAccumToY h' (n + 1)) hCoprodPullback
        have hE : F.droppedAccumMap (n + 1) hm =
            coprod.map (F.droppedAccumMap n hn) (F.droppedMap n hnlt) ≫
              S.accumCompose hab := by
          refine S'.accum_succ_hom_ext n ?_ ?_
          · exact (accumInl_droppedAccumMap F n hm).trans
              ((coprod.inl_map_assoc (F.droppedAccumMap n hn)
                  (F.droppedMap n hnlt) (S.accumCompose hab)).trans
                (congrArg
                  (fun t : (S.droppedAccum (F.reindex n) ⟶ S.droppedAccum (F.reindex (n + 1))) =>
                    F.droppedAccumMap n hn ≫ t)
                  (coprod_inl_accumCompose S hab))).symm
          · exact (accumInr_droppedAccumMap F n hm).trans
              ((coprod.inr_map_assoc (F.droppedAccumMap n hn)
                  (F.droppedMap n hnlt) (S.accumCompose hab)).trans
                (congrArg
                  (fun t : (S.droppedSubscheme (F.reindex n) ⟶ S.droppedAccum (F.reindex (n + 1))) =>
                    F.droppedMap n hnlt ≫ t)
                  (coprod_inr_accumCompose S hab))).symm
        exact isPullback_congr_fst hE hRestrict
  exact main j hj

def totalStageMap (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.length3) :
    S'.totalStage j ⟶ S.totalStage (F.reindex j) :=
  coprod.map (F.strictMap j hj) (F.droppedAccumMap j hj)

theorem totalStageMap_eq_coprod_map (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.length3) :
    F.totalStageMap j hj = coprod.map (F.strictMap j hj) (F.droppedAccumMap j hj) := rfl

theorem coprod_inl_totalStageMap (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.length3) :
    (coprod.inl : S'.strictSubscheme j ⟶ S'.totalStage j) ≫ F.totalStageMap j hj =
      F.strictMap j hj ≫
        (coprod.inl : S.strictSubscheme (F.reindex j) ⟶ S.totalStage (F.reindex j)) := by
  simp [EmbeddedSequenceBaseChange.totalStageMap]

theorem droppedToAccum_inr_totalStageMap (F : EmbeddedSequenceBaseChange S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.length3)
    (s : ℕ) (hs : s < j) :
    S'.droppedToAccum s j hs ≫ (coprod.inr : S'.droppedAccum j ⟶ S'.totalStage j) ≫
        F.totalStageMap j hj =
      F.droppedMap s (lt_of_lt_of_le hs hj) ≫
        S.droppedToAccum (F.reindex s) (F.reindex j) (F.reindex_lt_of_lt hs hj) ≫
          (coprod.inr : S.droppedAccum (F.reindex j) ⟶ S.totalStage (F.reindex j)) := by
  rw [F.totalStageMap_eq_coprod_map j hj, coprod.inr_map, ← Category.assoc,
    F.droppedToAccum_droppedAccumMap j hj s hs, Category.assoc]

theorem flat_totalStageMap (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups)
    (j : ℕ) (hj : j ≤ S'.length3) : AlgebraicGeometry.Flat (F.totalStageMap j hj) := by
  have hsq := is_pullback_coprod_map (F.strictMap j hj) (F.droppedAccumMap j hj)
    (S'.strictToY j) (S'.droppedAccumToY h' j) (S.strictToY (F.reindex j))
    (S.droppedAccumToY h (F.reindex j)) F.baseMap8 (F.isPullback_strictMap j hj)
    (F.isPullback_droppedAccumMap h h' j hj)
  have hFlat2 : AlgebraicGeometry.Flat F.baseMap8 := F.flat_targetMap
  rw [F.totalStageMap_eq_coprod_map j hj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip hFlat2

theorem isPullback_totalStageMap (F : EmbeddedSequenceBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.totalStepsAreBlowups) (h' : S'.totalStepsAreBlowups)
    (j : ℕ) (hj : j ≤ S'.length3) :
    IsPullback (F.totalStageMap j hj) ((S'.inducedSequence h').structureMap2 j)
      ((S.inducedSequence h).structureMap2 (F.reindex j)) F.baseMap8 := by
  have key := is_pullback_coprod_map (F.strictMap j hj)
    (F.droppedAccumMap j hj) (S'.strictToY j) (S'.droppedAccumToY h' j)
    (S.strictToY (F.reindex j)) (S.droppedAccumToY h (F.reindex j)) F.baseMap8
    (F.isPullback_strictMap j hj) (F.isPullback_droppedAccumMap h h' j hj)
  rw [S'.coprod_desc_eq_inducedStageToY h' j, S.coprod_desc_eq_inducedStageToY h (F.reindex j)] at key
  rw [F.totalStageMap_eq_coprod_map j hj]
  exact key

end EmbeddedSequenceBaseChange

end SchemeGeometry

end
