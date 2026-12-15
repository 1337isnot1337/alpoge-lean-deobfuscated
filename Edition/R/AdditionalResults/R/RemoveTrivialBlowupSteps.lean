/- Reading edition
Constructs a blowup sequence omitting unit ideal centers and proves that it preserves the
final scheme, its structure morphism, and constraints on center images.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace SchemeGeometry

namespace BlowupSequence2

variable {X : Scheme.{u}}

private theorem is_iso_transition_refl (s : BlowupSequence2 X) {i : ℕ} (h : i ≤ i) :
    IsIso (s.dropUnit h) := by
  have he : (homOfLE h : i ⟶ i).op = 𝟙 (Opposite.op i) := rfl
  have auxiliaryBlockCompatibility : s.dropUnit h = 𝟙 (s.modelOver i) := by
    rw [BlowupSequence2.transition_eq_tower_map, he]
    exact s.expTower.map_id (Opposite.op i)
  rw [auxiliaryBlockCompatibility]
  infer_instance

theorem is_iso_transition_of_centers_eq_top (s : BlowupSequence2 X) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ s.length) (h : ∀ i, a ≤ i → i < b → s.center i = ⊤) :
    IsIso (s.dropUnit hab) := by
  revert hb h
  induction b, hab using Nat.le_induction with
  | base =>
    intro _ _
    exact is_iso_transition_refl s _
  | succ b hab ih =>
    intro hb h
    have hbl : b ≤ s.length := le_trans (Nat.le_succ b) hb
    have hlt : b < s.length := lt_of_lt_of_le (Nat.lt_succ_self b) hb
    have hInvariant3 : s.center b = ⊤ := h b hab (Nat.lt_succ_self b)
    have : IsIso (s.dropUnit hab) :=
      ih hbl fun i hi hib => h i hi (Nat.lt_succ_of_lt hib)
    have hB : isBlowup (s.stepMap2 b) (s.center b) := s.step_center_spec b hlt
    rw [hInvariant3] at hB
    have : IsIso (s.dropUnit (Nat.le_succ b)) := by
      have h4 := hB.isIso_of_top
      rw [s.step_eq_transition b] at h4
      exact h4
    have h3 : IsIso (s.dropUnit (Nat.le_succ b) ≫ s.dropUnit hab) := inferInstance
    rw [s.transition_comp hab (Nat.le_succ b)] at h3
    exact h3

theorem exists_nonunit_center_or_end (s : BlowupSequence2 X) (a : ℕ) :
    ∃ i, a ≤ i ∧ (s.center i ≠ ⊤ ∨ s.length ≤ i) :=
  ⟨max a s.length, le_max_left _ _, Or.inr (le_max_right _ _)⟩

noncomputable def nextNonunitOrEnd (s : BlowupSequence2 X) (a : ℕ) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) (s.exists_nonunit_center_or_end a)

theorem next_nonunit_or_end_spec (s : BlowupSequence2 X) (a : ℕ) :
    a ≤ s.nextNonunitOrEnd a ∧ (s.center (s.nextNonunitOrEnd a) ≠ ⊤ ∨ s.length ≤ s.nextNonunitOrEnd a) :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) (s.exists_nonunit_center_or_end a)

theorem le_next_nonunit_or_end (s : BlowupSequence2 X) (a : ℕ) : a ≤ s.nextNonunitOrEnd a :=
  (s.next_nonunit_or_end_spec a).1

theorem next_center_ne_top_or_end (s : BlowupSequence2 X) (a : ℕ) :
    s.center (s.nextNonunitOrEnd a) ≠ ⊤ ∨ s.length ≤ s.nextNonunitOrEnd a :=
  (s.next_nonunit_or_end_spec a).2

theorem next_nonunit_or_end_min (s : BlowupSequence2 X) {a i : ℕ} (hi : a ≤ i)
    (h : s.center i ≠ ⊤ ∨ s.length ≤ i) : s.nextNonunitOrEnd a ≤ i :=
  @Nat.find_min' _ (fun _ => Classical.propDecidable _) (s.exists_nonunit_center_or_end a) i ⟨hi, h⟩

theorem next_nonunit_or_end_le_length (s : BlowupSequence2 X) {a : ℕ} (h : a ≤ s.length) :
    s.nextNonunitOrEnd a ≤ s.length :=
  s.next_nonunit_or_end_min h (Or.inr le_rfl)

theorem center_eq_top_before_next (s : BlowupSequence2 X) {a i : ℕ} (hai : a ≤ i)
    (h : i < s.nextNonunitOrEnd a) : s.center i = ⊤ := by
  by_contra hc
  exact absurd (s.next_nonunit_or_end_min hai (Or.inl hc)) (not_le.mpr h)

noncomputable def retainedIndex (s : BlowupSequence2 X) (j : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (s.nextNonunitOrEnd 0) (fun _ ih => s.nextNonunitOrEnd (ih + 1)) j

@[simp] theorem retained_index_zero (s : BlowupSequence2 X) : s.retainedIndex 0 = s.nextNonunitOrEnd 0 := rfl

@[simp] theorem retained_index_succ (s : BlowupSequence2 X) (j : ℕ) :
    s.retainedIndex (j + 1) = s.nextNonunitOrEnd (s.retainedIndex j + 1) := rfl

theorem retained_index_lt_succ (s : BlowupSequence2 X) (j : ℕ) : s.retainedIndex j < s.retainedIndex (j + 1) := by
  have h := s.le_next_nonunit_or_end (s.retainedIndex j + 1)
  rw [retained_index_succ]
  exact h

theorem succ_retained_index_le (s : BlowupSequence2 X) (j : ℕ) :
    s.retainedIndex j + 1 ≤ s.retainedIndex (j + 1) :=
  s.retained_index_lt_succ j

theorem strict_mono_retained_index (s : BlowupSequence2 X) : StrictMono s.retainedIndex :=
  strictMono_nat_of_lt_succ s.retained_index_lt_succ

theorem monotone_retained_index (s : BlowupSequence2 X) : Monotone s.retainedIndex :=
  s.strict_mono_retained_index.monotone

theorem le_retained_index (s : BlowupSequence2 X) (j : ℕ) : j ≤ s.retainedIndex j :=
  s.strict_mono_retained_index.le_apply

theorem retained_center_ne_top_or_end (s : BlowupSequence2 X) (j : ℕ) :
    s.center (s.retainedIndex j) ≠ ⊤ ∨ s.length ≤ s.retainedIndex j := by
  cases j with
  | zero => exact s.next_center_ne_top_or_end 0
  | succ j => exact s.next_center_ne_top_or_end (s.retainedIndex j + 1)

theorem center_eq_top_before_first (s : BlowupSequence2 X) {i : ℕ} (h : i < s.retainedIndex 0) :
    s.center i = ⊤ :=
  s.center_eq_top_before_next (Nat.zero_le i) h

theorem center_eq_top_between_retained (s : BlowupSequence2 X) {i j : ℕ} (h1 : s.retainedIndex j < i)
    (h2 : i < s.retainedIndex (j + 1)) : s.center i = ⊤ :=
  s.center_eq_top_before_next h1 h2

theorem exists_retained_index_ge_length (s : BlowupSequence2 X) : ∃ j, s.length ≤ s.retainedIndex j :=
  ⟨s.length, s.le_retained_index s.length⟩

noncomputable def trimmedLength (s : BlowupSequence2 X) : ℕ :=
  @Nat.find _ (fun _ => Classical.propDecidable _) s.exists_retained_index_ge_length

theorem length_le_retained_trimmed_length (s : BlowupSequence2 X) :
    s.length ≤ s.retainedIndex s.trimmedLength :=
  @Nat.find_spec _ (fun _ => Classical.propDecidable _) s.exists_retained_index_ge_length

private theorem retained_le_length_of_prior_lt (s : BlowupSequence2 X) (j : ℕ)
    (h : ∀ i, i < j → s.retainedIndex i < s.length) : s.retainedIndex j ≤ s.length := by
  cases j with
  | zero =>
      show s.nextNonunitOrEnd 0 ≤ s.length
      exact s.next_nonunit_or_end_le_length (Nat.zero_le _)
  | succ j =>
      have hj : s.retainedIndex j < s.length := h j (Nat.lt_succ_self j)
      show s.nextNonunitOrEnd (s.retainedIndex j + 1) ≤ s.length
      exact s.next_nonunit_or_end_le_length hj

theorem retained_trimmed_length_eq_length (s : BlowupSequence2 X) : s.retainedIndex s.trimmedLength = s.length := by
  refine le_antisymm (retained_le_length_of_prior_lt s s.trimmedLength ?_)
    s.length_le_retained_trimmed_length
  intro i hi
  have hMin2 := @Nat.find_min _ (fun _ => Classical.propDecidable _)
    s.exists_retained_index_ge_length i hi
  exact not_le.mp hMin2

theorem retained_index_lt_length (s : BlowupSequence2 X) {j : ℕ} (h : j < s.trimmedLength) :
    s.retainedIndex j < s.length := by
  have h' : ¬ (s.length ≤ s.retainedIndex j) :=
    @Nat.find_min _ (fun _ => Classical.propDecidable _) s.exists_retained_index_ge_length j h
  exact not_le.mp h'

theorem retained_index_le_length (s : BlowupSequence2 X) {j : ℕ} (h : j ≤ s.trimmedLength) :
    s.retainedIndex j ≤ s.length := by
  cases j with
  | zero => exact s.next_nonunit_or_end_le_length (Nat.zero_le _)
  | succ i =>
    have hi : i < s.trimmedLength := lt_of_lt_of_le (Nat.lt_succ_self i) h
    have hlt : s.retainedIndex i + 1 ≤ s.length := s.retained_index_lt_length hi
    exact s.next_nonunit_or_end_le_length hlt

theorem retained_center_ne_top (s : BlowupSequence2 X) {j : ℕ} (h : j < s.trimmedLength) :
    s.center (s.retainedIndex j) ≠ ⊤ := by
  rcases s.retained_center_ne_top_or_end j with hc | hc
  · exact hc
  · exact absurd hc (not_le.mpr (s.retained_index_lt_length h))

theorem is_iso_initial_gap (s : BlowupSequence2 X) :
    IsIso (s.dropUnit (Nat.zero_le (s.retainedIndex 0))) := by
  refine s.is_iso_transition_of_centers_eq_top (Nat.zero_le (s.retainedIndex 0)) ?_ ?_
  · exact s.next_nonunit_or_end_le_length (Nat.zero_le _)
  · intro i _ hi
    exact s.center_eq_top_before_first hi

theorem is_iso_between_retained_steps (s : BlowupSequence2 X) {j : ℕ} (h : j < s.trimmedLength) :
    IsIso (s.dropUnit (s.succ_retained_index_le j)) := by
  refine s.is_iso_transition_of_centers_eq_top (s.succ_retained_index_le j)
    (s.retained_index_le_length (Nat.succ_le_of_lt h)) ?_
  intro i hi hib
  exact s.center_eq_top_between_retained (Nat.lt_of_succ_le hi) hib

noncomputable def trimmedIsoZero (s : BlowupSequence2 X) : s.modelOver (s.retainedIndex 0) ≅ X :=
  haveI : IsIso (s.dropUnit (Nat.zero_le (s.retainedIndex 0))) := s.is_iso_initial_gap
  (asIso (s.dropUnit (Nat.zero_le (s.retainedIndex 0)))).trans s.isoZero

theorem trimmed_iso_zero_hom (s : BlowupSequence2 X) :
    s.trimmedIsoZero.hom = s.structureMap2 (s.retainedIndex 0) := by
  rw [stage_map_eq_transition_comp_iso]
  rfl

noncomputable def trimmedTower (s : BlowupSequence2 X) : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Monotone.functor s.monotone_retained_index).op ⋙ s.expTower

private theorem trimmed_step_spec (s : BlowupSequence2 X) (i : ℕ) (hi : i < s.trimmedLength) :
    isBlowup (s.trimmedTower.map (homOfLE (Nat.le_succ i)).op) (s.center (s.retainedIndex i)) := by
  have : IsIso (s.dropUnit (s.succ_retained_index_le i)) := s.is_iso_between_retained_steps hi
  have hB : isBlowup (s.stepMap2 (s.retainedIndex i)) (s.center (s.retainedIndex i)) :=
    s.step_center_spec (s.retainedIndex i) (s.retained_index_lt_length hi)
  have hcomp := hB.comp_iso (asIso (s.dropUnit (s.succ_retained_index_le i)))
  have heq : (asIso (s.dropUnit (s.succ_retained_index_le i))).hom ≫ s.stepMap2 (s.retainedIndex i)
      = s.dropUnit (s.monotone_retained_index (Nat.le_succ i)) := by
    rw [BlowupSequence2.step_eq_transition]
    exact s.transition_comp (Nat.le_succ (s.retainedIndex i)) (s.succ_retained_index_le i)
  rw [heq] at hcomp
  show isBlowup (s.dropUnit (s.monotone_retained_index (Nat.le_succ i))) (s.center (s.retainedIndex i))
  exact hcomp

noncomputable def trimUnitCenters (s : BlowupSequence2 X) : BlowupSequence2 X where
  length := s.trimmedLength
  expTower := s.trimmedTower
  isoZero := s.trimmedIsoZero
  center := fun j => s.center (s.retainedIndex j)
  stepSpec := s.trimmed_step_spec

@[simp] theorem trim_unit_centers_length (s : BlowupSequence2 X) : s.trimUnitCenters.length = s.trimmedLength := rfl

@[simp] theorem trim_unit_centers_model (s : BlowupSequence2 X) (j : ℕ) :
    s.trimUnitCenters.modelOver j = s.modelOver (s.retainedIndex j) := rfl

@[simp] theorem trim_unit_centers_center (s : BlowupSequence2 X) (j : ℕ) :
    s.trimUnitCenters.center j = s.center (s.retainedIndex j) := rfl

theorem trim_unit_centers_iso_zero (s : BlowupSequence2 X) : s.trimUnitCenters.isoZero = s.trimmedIsoZero := rfl

theorem trim_unit_centers_transition (s : BlowupSequence2 X) {j j' : ℕ} (h : j ≤ j') :
    s.trimUnitCenters.dropUnit h = s.dropUnit (s.monotone_retained_index h) := by
  rw [BlowupSequence2.transition_eq_tower_map, BlowupSequence2.transition_eq_tower_map]
  rfl

theorem trim_unit_centers_step (s : BlowupSequence2 X) (j : ℕ) :
    s.trimUnitCenters.stepMap2 j = s.dropUnit (s.monotone_retained_index (Nat.le_succ j)) := by
  rw [BlowupSequence2.step_eq_transition, trim_unit_centers_transition]

theorem trim_unit_centers_center_ne_top (s : BlowupSequence2 X) {j : ℕ} (h : j < s.trimUnitCenters.length) :
    s.trimUnitCenters.center j ≠ ⊤ := by
  exact s.retained_center_ne_top h

theorem trim_unit_centers_top (s : BlowupSequence2 X) : s.trimUnitCenters.top = s.top :=
  congrArg s.modelOver s.retained_trimmed_length_eq_length

private theorem structure_map_eq_of_index_eq (s : BlowupSequence2 X) {a b : ℕ} (h : a = b) :
    s.structureMap2 a = eqToHom (congrArg s.modelOver h) ≫ s.structureMap2 b := by
  subst h
  simp

theorem trim_unit_centers_structure_map (s : BlowupSequence2 X) (j : ℕ) :
    s.trimUnitCenters.structureMap2 j = s.structureMap2 (s.retainedIndex j) := by
  have h0 : s.trimUnitCenters.isoZero.hom = s.structureMap2 (s.retainedIndex 0) := s.trimmed_iso_zero_hom
  rw [stage_map_eq_transition_comp_iso, trim_unit_centers_transition, h0]
  exact s.transition_comp_structure_map _

theorem trim_unit_centers_top_map (s : BlowupSequence2 X) :
    s.trimUnitCenters.finalMap = eqToHom s.trim_unit_centers_top ≫ s.finalMap := by
  have h0 : s.trimUnitCenters.isoZero.hom = s.structureMap2 (s.retainedIndex 0) := s.trimmed_iso_zero_hom
  have h1 : s.trimUnitCenters.finalMap = s.structureMap2 (s.retainedIndex s.trimUnitCenters.length) := by
    rw [top_map_eq_stage_map_length, stage_map_eq_transition_comp_iso, trim_unit_centers_transition, h0]
    exact s.transition_comp_structure_map _
  rw [h1, top_map_eq_stage_map_length]
  exact structure_map_eq_of_index_eq s s.retained_trimmed_length_eq_length

theorem trimmed_top_map_eq_retained_map (s : BlowupSequence2 X) :
    s.trimUnitCenters.finalMap = s.structureMap2 (s.retainedIndex s.trimmedLength) := by
  rw [top_map_eq_stage_map_length]
  exact s.trim_unit_centers_structure_map _

theorem transport_trimmed_top_map (s : BlowupSequence2 X) :
    eqToHom s.trim_unit_centers_top.symm ≫ s.trimUnitCenters.finalMap = s.finalMap := by
  rw [trim_unit_centers_top_map, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

theorem trim_unit_centers_preserves_support (s : BlowupSequence2 X) {S : Set X} (h : s.centersSupportedOver S) :
    s.trimUnitCenters.centersSupportedOver S := by
  intro j hj x hx
  have hx' : x ∈ (s.center (s.retainedIndex j)).support := hx
  have h2 := h (s.retainedIndex j) (s.retained_index_lt_length hj) x hx'
  rw [trim_unit_centers_structure_map]
  exact h2

end BlowupSequence2

end SchemeGeometry
