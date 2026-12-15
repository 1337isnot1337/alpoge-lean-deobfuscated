/- Reading edition
Shows that transformed ideal supports lie over the original support throughout a marked
blowup sequence and that positive multiplicity gives the same containment for centers.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MarkedBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem stage_map_zero (s : MarkedBlowupSequence p I m E) :
    s.toBlowupSequence2.structureMap2 0 = s.toBlowupSequence2.isoZero.hom := by
  have h0 : s.toBlowupSequence2.dropUnit (le_refl 0) = 𝟙 (s.toBlowupSequence2.obj2 0) := by
    rw [BlowupSequence2.transition_eq_tower_map]
    have hHomRefl : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [hHomRefl, CategoryTheory.Functor.map_id]
  rw [BlowupSequence2.stage_map_eq_transition_comp_iso, h0, Category.id_comp]

theorem proj_succ_base_apply (s : MarkedBlowupSequence p I m E) (i : ℕ)
    (x : ↥(s.toBlowupSequence2.obj2 (i + 1))) :
    (s.toBlowupSequence2.structureMap2 (i + 1)).base x =
      (s.toBlowupSequence2.structureMap2 i).base ((s.toBlowupSequence2.stepMap2 i).base x) := by
  have h : s.toBlowupSequence2.stepMap2 i ≫ s.toBlowupSequence2.structureMap2 i =
      s.toBlowupSequence2.structureMap2 (i + 1) := by
    rw [s.toBlowupSequence2.step_eq_transition i]
    exact s.toBlowupSequence2.transition_comp_structure_map (Nat.le_succ i)
  rw [← h]
  rfl

theorem transition_succ_base_apply (s : MarkedBlowupSequence p I m E) {j i : ℕ} (hj : j ≤ i)
    (x : ↥(s.toBlowupSequence2.obj2 (i + 1))) :
    (s.toBlowupSequence2.dropUnit (hj.trans (Nat.le_succ i))).base x =
      (s.toBlowupSequence2.dropUnit hj).base ((s.toBlowupSequence2.stepMap2 i).base x) := by
  have h : s.toBlowupSequence2.stepMap2 i ≫ s.toBlowupSequence2.dropUnit hj =
      s.toBlowupSequence2.dropUnit (hj.trans (Nat.le_succ i)) := by
    rw [s.toBlowupSequence2.step_eq_transition i]
    exact s.toBlowupSequence2.transition_comp hj (Nat.le_succ i)
  rw [← h]
  rfl

theorem boundary_length (s : MarkedBlowupSequence p I m E) (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    (s.boundary i).length = E.length + i := by
  revert hi
  induction i with
  | zero =>
    intro _
    simp [s.boundary_zero]
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSequence2.length := Nat.lt_of_succ_le hi
    have h1 : (s.boundary (n + 1)).length = (s.boundary n).length + 1 := by
      rw [s.boundaryStep n hn]
      simp
    have h2 : (s.boundary n).length = E.length + n := ih (le_of_lt hn)
    omega

theorem comap_ideal_le_ideal_succ (s : MarkedBlowupSequence p I m E) (i : ℕ)
    (hi : i < s.toBlowupSequence2.length) :
    (s.ideal i).comap (s.toBlowupSequence2.stepMap2 i) ≤ s.ideal (i + 1) := by
  rw [← s.idealStep i hi]
  exact fun U => Ideal.mul_le_right

theorem support_succ_subset_preimage (s : MarkedBlowupSequence p I m E) (i : ℕ)
    (hi : i < s.toBlowupSequence2.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.toBlowupSequence2.obj2 (i + 1)))) ⊆
      ⇑(s.toBlowupSequence2.stepMap2 i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.toBlowupSequence2.obj2 i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.comap_ideal_le_ideal_succ i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

theorem support_subset_preimage_original (s : MarkedBlowupSequence p I m E) (i : ℕ)
    (hi : i ≤ s.toBlowupSequence2.length) :
    (((s.ideal i).support : Set ↥(s.toBlowupSequence2.obj2 i))) ⊆
      ⇑(s.toBlowupSequence2.structureMap2 i).base ⁻¹' ((I.support : Set ↥X)) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [s.boundary5, s.stage_map_zero]
    exact (Scheme.IdealSheafData.support_comap _ _).le
  | succ n ih =>
    intro hi x hx
    have hn : n < s.toBlowupSequence2.length := Nat.lt_of_succ_le hi
    have h1 : (s.toBlowupSequence2.stepMap2 n).base x ∈
        ((s.ideal n).support : Set ↥(s.toBlowupSequence2.obj2 n)) :=
      s.support_succ_subset_preimage n hn hx
    have h2 : (s.toBlowupSequence2.structureMap2 n).base ((s.toBlowupSequence2.stepMap2 n).base x) ∈
        (I.support : Set ↥X) := ih (le_of_lt hn) h1
    show (s.toBlowupSequence2.structureMap2 (n + 1)).base x ∈ (I.support : Set ↥X)
    rw [s.proj_succ_base_apply n x]
    exact h2

theorem center_support_subset_preimage (s : MarkedBlowupSequence p I m E) (hm : 1 ≤ m) (i : ℕ)
    (hi : i < s.toBlowupSequence2.length) :
    (((s.toBlowupSequence2.center i).support : Set ↥(s.toBlowupSequence2.obj2 i))) ⊆
      ⇑(s.toBlowupSequence2.structureMap2 i).base ⁻¹' ((I.support : Set ↥X)) := by
  intro x hx
  have h1 : x ∈ orderLocus (s.ideal i) m := s.stepValid i hi hx
  have h2 : x ∈ orderLocus (s.ideal i) 1 :=
    order_locus_antitone_threshold (s.ideal i) hm h1
  have h3 : x ∈ ((s.ideal i).support : Set ↥(s.toBlowupSequence2.obj2 i)) :=
    (mem_order_locus_one_iff (s.ideal i) x).mp h2
  exact s.support_subset_preimage_original i (le_of_lt hi) h3

theorem centers_over_original_support (s : MarkedBlowupSequence p I m E) (hm : 1 ≤ m) :
    s.toBlowupSequence2.centersSupportedOver ((I.support : Set ↥X)) := by
  intro i hi
  exact s.center_support_subset_preimage hm i hi

end MarkedBlowupSequence

theorem ResolutionProblem.Valid3.is_noetherian {T : ResolutionProblem.{u}} (hV : T.Valid3) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.structureMap2 := hV.valid6
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact noetherian_of_finite_type T.structureMap2

end SchemeGeometry
