/- Reading edition
Bounds the valuation loss from restricting to a large label subset and combines
collision-free restrictions into a lower bound for twisted double copies.
-/

module

public import P.Auxiliary.L.LabelCopyTensorConstructionsPart2
import P.Auxiliary.T.TransitiveActionCoveringBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : TensorValuation P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem copy_label_ne_zero (h0 : T ≠ 0) : copyLabel T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [copyLabel] using hx

theorem le_val_twisted_copy_of_injective [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, copyLabel (restrictedStabilizer (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (mkLabeled (copyLabel (restrictedStabilizer (A j) T u c) u c) (extendLabels p y))) :
    s + F.g (extendLabels p y) * Real.log (Fintype.card J) ≤ F.val (mkLabeled (frobeniusRootMatrix w T u c) (extendLabelsTwice p p y)) := by
  have chain := F.chain_of_normal (X := fun _ => X × I) (fun j => copyLabel (restrictedStabilizer (A j) T u c) u c) (extendLabels p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => extendLabels p y v) = F.g (extendLabels p y) :=
    F.g_eq_of_range_eq (by ext b; simp)
  have hy : extendLabelsTwice p p y = extendLabels p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.val_le_of_factorization (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ hWitness => by simp [hWitness]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, frobeniusRootMatrix, copyLabel, restrictedStabilizer, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem copy_label_large_subset_bound [Nonempty I] [MulAction.IsPretransitive G I] (hG : HasLabelSymmetry G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    copyLabel (restrictedStabilizer A T u c) u c ≠ 0 ∧ F.val (mkLabeled (copyLabel T u c) y') - F.g y' * Real.log R ≤
      F.val (mkLabeled (copyLabel (restrictedStabilizer A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := exists_finite_cover G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := copyLabel (restrictedStabilizer {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = copyLabel T u c := by
    ext z
    simp only [part, copyLabel, restrictedStabilizer, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, RatRestricts (part k) (copyLabel (restrictedStabilizer A T u c) u c) := by
    intro k
    refine RatRestricts.sub2 (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ hWitness => by simp [hWitness]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, copyLabel, restrictedStabilizer, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have hPartSumNeZero : ∑ k, part k ≠ 0 := hsum ▸ copy_label_ne_zero u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hPartSumNeZero
  refine ⟨(hres k).ne_zero_of_ne_zero hk, ?_⟩
  have := F.val_sum_le_log_card part y' (fun k _ => F.upper_companion (hres k) y') hPartSumNeZero
  rw [hsum, Fintype.card_fin] at this
  linarith

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
