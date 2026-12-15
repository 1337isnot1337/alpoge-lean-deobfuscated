/- Reading edition
Shows copied tensors stay nonzero and lose at most g·log R when restricted to a color set
covering half the colors, and combines injective translated families into a log |J| gain.
-/

module

public import P.Auxiliary.L.LabelCopyTensorConstructions
import P.Auxiliary.G.GroupActionCoveringLemmas

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]
variable (F : TensorValuation P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem copy_label_ne_zero (h0 : T ≠ 0) : copyLabel T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), by simpa [copyLabel] using hx⟩

theorem le_val_twisted_copy_of_injective [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, copyLabel (restrictedStabilizer (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (mkLabeled (copyLabel (restrictedStabilizer (A j) T u c) u c) (extendLabels p y))) :
    s + F.g (extendLabels p y) * Real.log (Fintype.card J) ≤
      F.val (mkLabeled (frobeniusRootMatrix w T u c) (extendLabelsTwice p p y)) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hc :=
    F.chain_of_normal (fun j => copyLabel (restrictedStabilizer (A j) T u c) u c) (extendLabels p y) univ univ_nonempty h j₀
  rw [F.g_eq_of_range_eq (y' := extendLabels p y) (Set.ext fun q => ⟨fun ⟨v, hWitness⟩ => ⟨v.1, hWitness⟩,
    fun ⟨v, hWitness⟩ => ⟨⟨v, mem_univ v⟩, hWitness⟩⟩)] at hc
  refine hc.trans ?_
  rw [show extendLabelsTwice p p y = extendLabels p y ∘ Option.join from
    funext fun o => by rcases o with _ | _ | _ <;> rfl]
  refine F.val_le_of_factorization Option.join _ (frobeniusRootMatrix w T u c)
    (fun (o : Option V) (b : (X × I) × J) => o.elim (if b.1.2 ∈ A b.2 then (1 : ℚ) else 0)
      fun v => if v = u then (if c b.1.1 ∈ A b.2 then 1 else 0) else 1)
    (fun (o : Option (Option V)) (b : (X × I) × J) =>
      o.elim ((b.1.1, w b.2 • b.1.2), b.2) fun _ => b)
    (fun z => ?_) _
  rw [sum_eq_single (z (some u)).2 (fun m _ hm => if_neg fun hz => hm (hz.1 _ (mem_univ _)).symm)
    (fun h => absurd (mem_univ _) h)]
  by_cases hj : (z none).2 = (z (some u)).2
  · simp [copyLabel, restrictedStabilizer, frobeniusRootMatrix, Fintype.prod_option, Option.forall, hj]
    split_ifs <;> simp_all
  · simp [copyLabel, restrictedStabilizer, frobeniusRootMatrix, Fintype.prod_option, Option.forall, hj]
    intro h4 h5
    exact Eq.symm (if_neg fun ⟨_, h3, hMatch⟩ =>
      hj (hinj _ _ _ h4 (h3 ▸ h5) (hMatch.trans (by rw [h3]))).symm)

theorem copy_label_large_subset_bound [Nonempty I] [MulAction.IsPretransitive G I] (hG : HasLabelSymmetry G T u c) (h0 : T ≠ 0)
    {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R)
    (y' : Option V → P) :
    copyLabel (restrictedStabilizer A T u c) u c ≠ 0 ∧
      F.val (mkLabeled (copyLabel T u c) y') - F.g y' * Real.log R ≤
        F.val (mkLabeled (copyLabel (restrictedStabilizer A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := exists_finite_cover G hA hR
  choose r hr hc using fun k => hG (g k)
  let a (k : Fin R) (o : Option V) (b : X × I) : ℚ :=
    o.elim (if κ b.2 = k then 1 else 0) fun _ => 1
  let r' (k : Fin R) (o : Option V) (b : X × I) : X × I :=
    o.elim (b.1, g k • b.2) fun v => (r k v b.1, b.2)
  have hS (k : Fin R) (z : Option V → X × I) :
      (if κ (z none).2 = k then copyLabel T u c z else 0) =
        (∏ o, a k o (z o)) * copyLabel (restrictedStabilizer A T u c) u c fun o => r' k o (z o) := by
    simp only [a, r', Fintype.prod_option, Option.elim, prod_const_one, mul_one, copyLabel, restrictedStabilizer,
      hc, hr, smul_left_cancel_iff]
    by_cases hk : κ (z none).2 = k
    · subst hk
      by_cases he : c (z (some u)).1 = (z none).2
      · simp [he, hκ]
      · simp [he]
    · simp [hk]
  have hW : copyLabel (restrictedStabilizer A T u c) u c ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 (copy_label_ne_zero (u := u) (c := c) h0)
    intro h
    apply hz
    simpa [h] using hS (κ (z none).2) z
  refine ⟨hW, ?_⟩
  have hsum : (∑ k, fun z => if κ (z none).2 = k then copyLabel T u c z else 0) =
      copyLabel T u c := by
    funext z; simp [Finset.sum_apply]
  have := F.val_sum_le_log_card (fun k z => if κ (z none).2 = k then copyLabel T u c z else 0) y'
    (s := F.val (mkLabeled (copyLabel (restrictedStabilizer A T u c) u c) y'))
    (fun k _ => F.val_le_of_factorization id _ _ (a k) (r' k) (hS k) y')
    (by rw [hsum]; exact copy_label_ne_zero (u := u) (c := c) h0)
  rw [hsum, Fintype.card_fin] at this
  linarith

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
