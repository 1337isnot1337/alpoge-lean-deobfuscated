/- Reading edition
Proves triangle-type estimates for the relational defect under joins and meets of
subspaces, defines asymptotic vanishing of the defect along a filter, and shows stability
under transitivity, joins, meets and finite combinations.
-/

module

public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι : Type} [Fintype ι]

theorem rel_sup_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle _ (A' ⊔ B) _).trans <| add_le_add (M.rel_sup_le A A' B) <| by
    simpa only [sup_comm A'] using M.rel_sup_le B B' A'

theorem rel_inf_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.rel_triangle _ (A' ⊓ B) _).trans <| add_le_add (M.rel_inf_le A A' B) <| by
    simpa only [inf_comm A'] using M.rel_inf_le B B' A'

theorem rel_mono_antitone {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.rel_mono_left hA B).trans (M.rel_anti_right A' hB)

theorem rel_le_add_of_le_sup {P P' Q X : M.toSubmoduleModel.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.rel_sup_left ((X ⊔ P') ⊓ Q) P']
  exact (M.rel_triangle _ _ _).trans <| add_le_add ((M.rel_eq_of_inf_eq h).trans_le <|
    (M.rel_mono_left hX _).trans (M.rel_sup_le P P' Q)) le_rfl

theorem exists_subinterval_rel_le {P : ℝ → M.toSubmoduleModel.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd : 0 < d := div_pos (sub_pos.2 hst) hnPos
  have hnd : n * d = t - s := mul_div_cancel₀ _ hnPos.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def ControlledApprox {α : Type} (l : Filter α) (A B : α → M.toSubmoduleModel.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace ControlledApprox
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toSubmoduleModel.Sub ι}

theorem of_eventually_le_tendsto_zero {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.ControlledApprox l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => zero_le) h

theorem of_le2 (h : ∀ᶠ x in l, A x ≤ B x) : M.ControlledApprox l A B :=
  of_eventually_le_tendsto_zero tendsto_const_nhds (h.mono fun _ hx => (M.rel_eq_zero_of_le hx).le)

theorem trans (h : M.ControlledApprox l A B) (h' : M.ControlledApprox l B C) : M.ControlledApprox l A C :=
  of_eventually_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ => M.rel_triangle _ _ _)

theorem mono (h : M.ControlledApprox l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.ControlledApprox l A B :=
  of_eventually_le_tendsto_zero h ((hA.and hB).mono fun _ hx => M.rel_mono_antitone hx.1 hx.2)

theorem sup2 (h : M.ControlledApprox l A A') (h' : M.ControlledApprox l B B') :
    M.ControlledApprox l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  of_eventually_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ => M.rel_sup_le_add _ _ _ _)

theorem inf2 (h : M.ControlledApprox l A A') (h' : M.ControlledApprox l B B') :
    M.ControlledApprox l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  of_eventually_le_tendsto_zero (by simpa using h.add h') (.of_forall fun _ => M.rel_inf_le_add _ _ _ _)

theorem sup_left (h : M.ControlledApprox l A C) (h' : M.ControlledApprox l B C) : M.ControlledApprox l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using ControlledApprox.sup2 h h'

theorem inf_right (h : M.ControlledApprox l A B) (h' : M.ControlledApprox l A C) : M.ControlledApprox l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using ControlledApprox.inf2 h h'

theorem finset_sup_left {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleModel.Sub ι}
    (h : ∀ j ∈ s, M.ControlledApprox l (F j) C) : M.ControlledApprox l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le2 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).sup_left (ih fun i hi => h i (by simp [hi]))

theorem finset_inf_right {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleModel.Sub ι}
    (h : ∀ j ∈ s, M.ControlledApprox l A (F j)) : M.ControlledApprox l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le2 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).inf_right (ih fun i hi => h i (by simp [hi]))

theorem rel_eq_zero_iff [l.NeBot] {X Y : M.toSubmoduleModel.Sub ι} (h : M.ControlledApprox l (fun _ => X) fun _ => Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end ControlledApprox
end MeasuredSystem

namespace StrictMeasuredSystem
variable {R : Type} [CommRing R] (M : StrictMeasuredSystem.{u} R) {ι : Type} [Fintype ι] {A B : M.toSubmoduleModel.Sub ι}

theorem le_of_rel_small (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem le_of_asymptotic_const {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toMeasuredSystem.ControlledApprox l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict (MeasuredSystem.ControlledApprox.rel_eq_zero_iff h)
end StrictMeasuredSystem

end AuxiliaryTheory
