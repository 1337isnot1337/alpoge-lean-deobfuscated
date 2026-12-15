/- Reading edition
Builds limits of monotone and antitone families of closed subobjects with bounded relative
distance, gives existence of closed infima and suprema, and shows a closed subobject at
finite distance lies in the lattice.
-/

module
public import P.Auxiliary.S.ShiftedLatticeJoinUnitLemmas

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.ClosedSubmoduleTheory
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem le_of_rel_tendsto_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n =>
    (T.rel_mono_left (hX n) Y).trans (T.rel_anti_right _ (hY n))

theorem tendsto_rel_sup_zero (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.rel_sup_le _ _ X

theorem exists_limit_of_antitone_rel_bounded (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n => T.strict (h0 n), hB⟩

theorem exists_limit_of_monotone_rel_bounded (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n => T.strict (h0 n), hB⟩

theorem rel_shifted_unit_ne_top (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.joinShiftedUnit φ S) (T.scale2 φ (T.o.pow ι)) ≠ ∞ :=
  T.rel_ne_top ⟨_, lowSup_mem φ hS⟩ ⟨_, shifted_unit_mem φ⟩

theorem joinShiftedUnit_succ_sup_unit (n : ℕ) (S : T.Sub ι) : T.joinShiftedUnit (n + 1 : ℕ) S ⊔ T.scale2 n (T.o.pow ι) = T.joinShiftedUnit n S :=
  joinShiftedUnit_absorb (by exact_mod_cast n.le_succ) S

theorem exists_closed_limit_of_antitone (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.joinShiftedUnit n S ≤ T.joinShiftedUnit n (A k)) ∧
      Tendsto (fun k => T.rel (T.joinShiftedUnit n (A k)) (T.joinShiftedUnit n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := exists_limit_of_antitone_rel_bounded (A := fun k => T.joinShiftedUnit n (A k)) (fun k => lowSup_mem _ (hA k))
    (fun k l h => joinShiftedUnit_mono _ (anti h)) (rel_shifted_unit_ne_top n (hA 0)) fun k =>
      T.rel_anti_right _ (shifted_unit_le_joinShiftedUnit _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.scale2 n (T.o.pow ι) := by
    have hs := by simpa only [joinShiftedUnit_succ_sup_unit] using tendsto_rel_sup_zero (hlim (n + 1)) (T.scale2 n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.scale2 n (T.o.pow ι) ≤ T.joinShiftedUnit n (A k) :=
      joinShiftedUnit_succ_sup_unit n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_rel_tendsto_zero (B := fun _ => _) hs (hle n) fun _ => le_rfl)
      (le_of_rel_tendsto_zero (B := fun _ => _) (hlim n) le fun _ => le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.joinShiftedUnit n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem exists_closed_limit_of_monotone (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.joinShiftedUnit n (A k) ≤ T.joinShiftedUnit n S) ∧
        Tendsto (fun k => T.rel (T.joinShiftedUnit n S) (T.joinShiftedUnit n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := exists_limit_of_monotone_rel_bounded (A := fun k => T.joinShiftedUnit n (A k)) (fun k => lowSup_mem _ (hA k))
    (fun k l h => joinShiftedUnit_mono _ (mono h)) (rel_shifted_unit_ne_top n hU) fun k =>
      (T.rel_mono_left (joinShiftedUnit_mono _ (hAU k)) _).trans (T.rel_anti_right _ (shifted_unit_le_joinShiftedUnit _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.scale2 n (T.o.pow ι) := by
    have hs := by simpa only [joinShiftedUnit_succ_sup_unit] using tendsto_rel_sup_zero (hlim (n + 1)) (T.scale2 n (T.o.pow ι))
    have le k : T.joinShiftedUnit n (A k) ≤ L (n + 1) ⊔ T.scale2 n (T.o.pow ι) :=
      joinShiftedUnit_succ_sup_unit n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (le_of_rel_tendsto_zero (A := fun _ => _) (hlim n) (fun _ => le_rfl) le)
      (le_of_rel_tendsto_zero (A := fun _ => _) hs (fun _ => le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.joinShiftedUnit n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem closedInf_eq_of_isClosedGLB {s : Set (T.Sub ι)} (h : T.isClosedGLB s S) : T.closedInf s = S := by
  have e : ∃ S, T.isClosedGLB s S := ⟨S, h⟩
  simp only [Closed2.closedInf, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem closedSup_eq_of_isClosedLUB {s : Set (T.Sub ι)} (h : T.isClosedLUB s S) : T.closedSup s = S := by
  have e : ∃ S, T.isClosedLUB s S := ⟨S, h⟩
  simp only [Closed2.closedSup, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

theorem exists_closedGLB_of_antitone {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.isClosedGLB (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.joinShiftedUnit φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := exists_closed_limit_of_antitone (A := fun k : ℕ => A k) (fun k => hA k)
    fun k l h => anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA => le_of_le_joinShiftedUnit hB hS fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_le_joinShiftedUnit hS (hA t) fun n =>
      ((height_le_append_identity _ S).trans ((hle n).1 ⌈t⌉₊)).trans (joinShiftedUnit_mono _ (anti (Nat.le_ceil t)))
  · exact le_of_rel_tendsto_zero (B := fun _ => _) (hle n).2
      (fun k => (hBA _ ⟨k, rfl⟩).trans (height_le_append_identity _ _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.rel_mono_left ((anti (Nat.floor_le ht)).trans (height_le_append_identity _ _)) _).trans
      (T.rel_anti_right _ (joinShiftedUnit_antitone (Nat.le_ceil φ) S))

theorem exists_closedLUB_of_monotone {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.isClosedLUB (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel S (T.joinShiftedUnit φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := exists_closed_limit_of_monotone (A := fun k : ℕ => A k) (fun k => hA k)
    (fun k l h => mono (Nat.cast_le.2 h)) hU fun k => hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB => le_of_le_joinShiftedUnit hS hB fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact le_of_le_joinShiftedUnit (hA t) hS fun n =>
      ((mono (Nat.le_ceil t)).trans (height_le_append_identity _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact le_of_rel_tendsto_zero (A := fun _ => _) (hle n).2 (fun _ => height_le_append_identity _ _)
      fun k => joinShiftedUnit_mono _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.rel_anti_right _
      ((joinShiftedUnit_mono _ (mono (Nat.floor_le t.2))).trans (joinShiftedUnit_antitone (Nat.le_ceil φ) _))).trans
      (T.rel_mono_left (height_le_append_identity _ S) _)

theorem rel_lowOne_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (lowSup_mem 0 hS)).1 (T.rel_mono_left (height_le_append_identity 0 S) _)

theorem mem_lattice_of_rel_unit_ne_top (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := exists_limit_of_antitone_rel_bounded (A := fun n : ℕ => T.joinShiftedUnit n S) (fun n => lowSup_mem _ hS)
    (fun m n h => joinShiftedUnit_antitone (Nat.cast_le.2 h) S) h fun n =>
      (T.rel_anti_right _ (height_le_append_identity _ S)).trans <| (T.rel_sup_left_comm _ S).le.trans <|
        T.rel_mono_left (T.pow_le_pow_of_le _ (Nat.cast_nonneg 0) _ (T.closure3 ι (T.base_mem_closed ι))) S
  exact le_antisymm (le_of_le_joinShiftedUnit (T.closure3 ι hB) hS hBS)
    (le_of_rel_tendsto_zero (B := fun _ => B) hlim (fun _ => height_le_append_identity _ S) fun _ => le_rfl) ▸ hB

end AuxiliaryTheory.ClosedSubmoduleTheory
