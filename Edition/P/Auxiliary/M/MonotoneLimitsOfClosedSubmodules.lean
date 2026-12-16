/- Reading edition
Builds closed infima of antitone families and suprema of C-bounded monotone families
via shifted-unit joins, and puts S in T.C ι with T.rel (T.o.pow ι) S ≠ ∞ in T.L ι.
-/

module

public import P.Auxiliary.S.ShiftedUnitJoinsAndRelationRecovery

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.ClosedSubmoduleTheory
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_rel_tendsto_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toMeasuredSystem.rel_mono_left (hX n) Y).trans (T.toMeasuredSystem.rel_anti_right _ (hY n))

theorem tendsto_rel_sup_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toMeasuredSystem.rel_sup_le _ _ _

theorem exists_limit_of_antitone_rel_bounded (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem exists_limit_of_monotone_rel_bounded (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem rel_shifted_unit_ne_top (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.joinShiftedUnit φ S) (T.scale2 φ (T.o.pow ι)) ≠ ∞ :=
  MeasuredLattice.rel_ne_top (N := T.toMeasuredLattice) ⟨_, joinShiftedUnit_mem_lattice φ hS⟩ ⟨_, shifted_unit_mem φ⟩

theorem joinShiftedUnit_succ_sup_unit (n : ℕ) (S : T.Sub ι) : T.joinShiftedUnit (n + 1 : ℕ) S ⊔ T.scale2 n (T.o.pow ι) = T.joinShiftedUnit n S :=
  joinShiftedUnit_absorb (Nat.cast_le.2 n.le_succ) S

theorem exists_closed_limit_of_antitone (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.joinShiftedUnit n S ≤ T.joinShiftedUnit n (A k)) ∧ Tendsto (fun k => T.rel (T.joinShiftedUnit n (A k)) (T.joinShiftedUnit n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => exists_limit_of_antitone_rel_bounded (A := fun k => T.joinShiftedUnit n (A k))
    (fun k => joinShiftedUnit_mem_lattice n (hA k)) (fun k k' h => joinShiftedUnit_mono n (anti h)) (rel_shifted_unit_ne_top n (hA 0))
    fun k => T.toMeasuredSystem.rel_anti_right _ (shifted_unit_le_joinShiftedUnit n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_rel_tendsto_zero (tendsto_rel_sup_zero (lim (n + 1)) _) (fun k => (le n k).trans (joinShiftedUnit_succ_sup_unit n _).ge) fun _ => le_rfl)
    (le_of_rel_tendsto_zero (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (joinShiftedUnit_succ_sup_unit n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.joinShiftedUnit n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem exists_closed_limit_of_monotone (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.joinShiftedUnit n (A k) ≤ T.joinShiftedUnit n S) ∧ Tendsto (fun k => T.rel (T.joinShiftedUnit n S) (T.joinShiftedUnit n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => exists_limit_of_monotone_rel_bounded (A := fun k => T.joinShiftedUnit n (A k))
    (fun k => joinShiftedUnit_mem_lattice n (hA k)) (fun k k' h => joinShiftedUnit_mono n (mono h)) (rel_shifted_unit_ne_top n hU)
    fun k => (T.toMeasuredSystem.rel_mono_left (joinShiftedUnit_mono n (hAU k)) _).trans
      (T.toMeasuredSystem.rel_anti_right _ (shifted_unit_le_joinShiftedUnit n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (le_of_rel_tendsto_zero (lim n) (fun _ => le_rfl)
      fun k => (joinShiftedUnit_succ_sup_unit n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (le_of_rel_tendsto_zero (tendsto_rel_sup_zero (lim (n + 1)) _) (fun _ => le_rfl) fun k => (joinShiftedUnit_succ_sup_unit n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.joinShiftedUnit n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem closedInf_eq_of_isClosedGLB {s : Set (T.Sub ι)} (h : T.isClosedGLB s S) : T.closedInf s = S := by
  have ex : ∃ S, T.isClosedGLB s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [closedInf, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem closedSup_eq_of_isClosedLUB {s : Set (T.Sub ι)} (h : T.isClosedLUB s S) : T.closedSup s = S := by
  have ex : ∃ S, T.isClosedLUB s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [closedSup, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem exists_closedGLB_of_antitone {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.isClosedGLB (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.joinShiftedUnit φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := exists_closed_limit_of_antitone (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_le_joinShiftedUnit hS (hA t) fun n => ?_,
    fun B hB le => le_of_le_joinShiftedUnit hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (le_joinShiftedUnit n S).trans (((h n).1 ⌈t⌉₊).trans (joinShiftedUnit_mono n (anti (Nat.le_ceil t))))
  · exact le_of_rel_tendsto_zero (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (le_joinShiftedUnit n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toMeasuredSystem.rel_mono_left ((anti (Nat.floor_le ht)).trans (le_joinShiftedUnit _ _)) _).trans
      (T.toMeasuredSystem.rel_anti_right _ (joinShiftedUnit_antitone (Nat.le_ceil φ) S))

theorem exists_closedLUB_of_monotone {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.isClosedLUB (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.joinShiftedUnit φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := exists_closed_limit_of_monotone (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => le_of_le_joinShiftedUnit (hA t) hS fun n => ?_,
    fun B hB le => le_of_le_joinShiftedUnit hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (le_joinShiftedUnit n _)).trans ((h n).1 ⌈t⌉₊)
  · exact le_of_rel_tendsto_zero (h n).2 (fun _ => le_joinShiftedUnit n S) fun k => joinShiftedUnit_mono n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toMeasuredSystem.rel_mono_left (le_joinShiftedUnit _ S) _).trans (T.toMeasuredSystem.rel_anti_right _
      ((joinShiftedUnit_antitone (Nat.le_ceil φ) _).trans (joinShiftedUnit_mono φ (mono (Nat.floor_le zero_le)))))

theorem rel_base_pow_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (joinShiftedUnit_mem_lattice 0 hS)).1 (T.toMeasuredSystem.rel_mono_left (le_joinShiftedUnit 0 S) _)

theorem mem_lattice_of_rel_unit_ne_top (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := exists_limit_of_antitone_rel_bounded (A := fun n => T.joinShiftedUnit n S) (fun n => joinShiftedUnit_mem_lattice n hS)
    (fun n n' hn => joinShiftedUnit_antitone (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (joinShiftedUnit_mem_lattice (0 : ℕ) hS)).1, h⟩)
    fun n => (T.rel_triangle _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toMeasuredSystem.rel_anti_right _ (le_joinShiftedUnit n S)) _)
  rwa [le_antisymm (le_of_rel_tendsto_zero lim (fun n => le_joinShiftedUnit n S) fun _ => le_rfl) (le_of_le_joinShiftedUnit (T.lattice_le_closed ι hB) hS le)]

end AuxiliaryTheory.ClosedSubmoduleTheory
