/- Reading edition
Establishes composition and identity laws for tower transitions, describes the maps to the
base, and computes both projections after base change.
-/

import Mathlib
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace SchemeGeometry.BlowupSequence2

variable {X : Scheme.{u}}

theorem transition_eq_tower_map (s : BlowupSequence2 X) {i i' : ℕ} (h : i ≤ i') :
    s.dropUnit h = s.expTower.map (homOfLE h).op := rfl

theorem transition_comp (s : BlowupSequence2 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    s.dropUnit hjl ≫ s.dropUnit hij = s.dropUnit (hij.trans hjl) :=
  (s.expTower.map_comp (homOfLE hjl).op (homOfLE hij).op).symm

theorem transition_refl (s : BlowupSequence2 X) {i : ℕ} (h : i ≤ i) : s.dropUnit h = 𝟙 (s.modelOver i) := by
  rw [transition_eq_tower_map, show (homOfLE h).op = 𝟙 (op i) from rfl, s.expTower.map_id]

theorem step_eq_transition (s : BlowupSequence2 X) (i : ℕ) :
    s.stepMap2 i = s.dropUnit (Nat.le_succ i) := rfl

theorem step_center_spec (s : BlowupSequence2 X) (i : ℕ) (h : i < s.length) :
    isBlowup (s.stepMap2 i) (s.center i) := s.stepSpec i h

theorem stage_map_eq_transition_comp_iso (s : BlowupSequence2 X) (i : ℕ) :
    s.structureMap2 i = s.dropUnit (Nat.zero_le i) ≫ s.isoZero.hom := rfl

theorem stage_map_zero (s : BlowupSequence2 X) : s.structureMap2 0 = s.isoZero.hom := by
  rw [stage_map_eq_transition_comp_iso, s.transition_refl, Category.id_comp]

theorem stage_map_succ (s : BlowupSequence2 X) (i : ℕ) :
    s.structureMap2 (i + 1) = s.stepMap2 i ≫ s.structureMap2 i := by
  rw [step_eq_transition]
  exact (s.transition_comp_structure_map (Nat.le_succ i)).symm

theorem top_map_eq_stage_map_length (s : BlowupSequence2 X) : s.finalMap = s.structureMap2 s.length := rfl

theorem base_change_transition_comp_fst (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackTransition φ h ≫ pullback.fst φ (s.structureMap2 i) = pullback.fst φ (s.structureMap2 i') :=
  Eq.trans (pullback.lift_fst _ _ _) (Category.comp_id _)

theorem base_change_transition_comp_snd (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.pullbackTransition φ h ≫ pullback.snd φ (s.structureMap2 i)
      = pullback.snd φ (s.structureMap2 i') ≫ s.dropUnit h :=
  pullback.lift_snd _ _ _

end SchemeGeometry.BlowupSequence2
