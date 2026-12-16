/- Reading edition
Proves M.rel lattice bounds and ε-small subintervals for antitone P with finite M.rel
(P s) (P t). Defines one-sided asymptotic order via M.rel → 0 with transitivity,
finite joins and meets, and constant A ≤ B on NeBot filters under strictness.
-/

module

public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle _ (A' ⊔ B) _).trans (add_le_add (M.rel_sup_le _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.rel_sup_le _ _ _

theorem rel_inf_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.rel_triangle _ (A' ⊓ B) _).trans (add_le_add (M.rel_inf_le _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.rel_inf_le _ _ _

theorem rel_mono_antitone {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_mono_left hA B).trans (M.rel_anti_right A' hB)

theorem rel_le_add_of_le_sup {P P' Q X : M.toSubmoduleModel.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have hSupLeSup : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.rel_mono_left le_sup_left P').trans
    ((M.rel_triangle (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.rel_inf_right]
    exact (M.rel_mono_left hSupLeSup _).trans (M.rel_sup_le _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.rel_sup_left_comm, inf_comm]

theorem exists_subinterval_rel_le {P : ℝ → M.toSubmoduleModel.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.rel_anti_right _ (hP (ht n))))

def AsymptoticallyLe {α : Type} (l : Filter α) (A B : α → M.toSubmoduleModel.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace AsymptoticallyLe
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toSubmoduleModel.Sub ι}

theorem of_eventually_le_tendsto_zero {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.AsymptoticallyLe l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem of_le2 (h : ∀ᶠ x in l, A x ≤ B x) : M.AsymptoticallyLe l A B :=
  of_eventually_le_tendsto_zero tendsto_const_nhds (h.mono fun _ hx => (M.rel_eq_zero_of_le hx).le)

theorem trans (h : M.AsymptoticallyLe l A B) (h' : M.AsymptoticallyLe l B C) : M.AsymptoticallyLe l A C :=
  of_eventually_le_tendsto_zero (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_triangle _ _ _)

theorem mono (h : M.AsymptoticallyLe l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.AsymptoticallyLe l A B :=
  ((of_le2 hA).trans h).trans (of_le2 hB)

theorem sup2 (h : M.AsymptoticallyLe l A A') (h' : M.AsymptoticallyLe l B B') : M.AsymptoticallyLe l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  of_eventually_le_tendsto_zero (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_sup_le_add _ _ _ _)

theorem inf2 (h : M.AsymptoticallyLe l A A') (h' : M.AsymptoticallyLe l B B') : M.AsymptoticallyLe l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  of_eventually_le_tendsto_zero (by simpa using Tendsto.add h h') (.of_forall fun _ => M.rel_inf_le_add _ _ _ _)

theorem sup_left (h : M.AsymptoticallyLe l A C) (h' : M.AsymptoticallyLe l B C) : M.AsymptoticallyLe l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.sup2 h'

theorem inf_right (h : M.AsymptoticallyLe l A B) (h' : M.AsymptoticallyLe l A C) : M.AsymptoticallyLe l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.inf2 h'

theorem finset_sup_left {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleModel.Sub ι} (h : ∀ j ∈ s, M.AsymptoticallyLe l (F j) C) :
    M.AsymptoticallyLe l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le2 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).sup_left (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem finset_inf_right {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleModel.Sub ι} (h : ∀ j ∈ s, M.AsymptoticallyLe l A (F j)) :
    M.AsymptoticallyLe l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le2 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).inf_right (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem rel_eq_zero_of_const [l.NeBot] {X Y : M.toSubmoduleModel.Sub ι} (h : M.AsymptoticallyLe l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end AsymptoticallyLe
end MeasuredSystem

namespace StrictMeasuredSystem
variable {R : Type} [CommRing R] (M : StrictMeasuredSystem.{u} R) {ι : Type} [Fintype ι] {A B : M.toSubmoduleModel.Sub ι}

theorem le_of_rel_small (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem le_of_asymptotic_const {α : Type} {l : Filter α} [l.NeBot] (h : M.toMeasuredSystem.AsymptoticallyLe l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.rel_eq_zero_of_const
end StrictMeasuredSystem

end AuxiliaryTheory
