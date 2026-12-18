/- Reading edition
Collects counting lemmas on fibers, residue classes and Boolean splits, then builds
balanced colorings and injective selectors and bounds squared fiber counts against a
quadratic budget.
-/

module

public import P.Auxiliary.G.GradedFamiliesAndLocalProductExpansions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.TranslationRoutingExistence
open Finset FiniteConstructions Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.empty2
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma count_rank_mod_le (S : J → Prop) (h i : ℕ) :
    h * countSatisfying (fun j => S j ∧ growthRate S j % h = i) ≤ countSatisfying S + h := by
  have k : countSatisfying (fun j => S j ∧ growthRate S j % h = i) ≤ countSatisfying S / h + 1 := by
    refine (card_le_card_of_injOn (fun j => growthRate S j / h) (t := range (countSatisfying S / h + 1))
      (fun j hj => ?_) fun a ha b hb e => ?_).trans_eq (card_range _)
    · simp at hj ⊢
      exact Nat.div_le_div_right (rank_lt_card (S := S) hj.1).le
    · simp at ha hb
      refine rank_injective ha.1 hb.1 ?_
      rw [← Nat.div_add_mod (growthRate S a) h, ← Nat.div_add_mod (growthRate S b) h, ha.2, hb.2]
      exact congrArg (h * · + i) e
  nlinarith [Nat.mul_div_le (countSatisfying S) h]

lemma count_eq_sum_fibers (S : J → Prop) (b : J → H) : countSatisfying S = ∑ v, countSatisfying fun j => S j ∧ b j = v := by
  simp only [count_eq_sum_indicator]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases hs : S j <;> simp [hs]

lemma count_prod_bool (p : J × Bool → Prop) :
    countSatisfying p = countSatisfying (fun j => p (j, true)) + countSatisfying fun j => p (j, false) := by
  simp only [count_eq_sum_indicator, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma count_rank_mod_fiber_le (a b : J → H) (u : H) (i : ℕ) :
    card H * countSatisfying (fun j => a j = u ∧ growthRate (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      countSatisfying (a · = u) + card H * card H := by
  rw [count_eq_sum_fibers _ b, count_eq_sum_fibers (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (countSatisfying (fun j => a j = u ∧ b j = v) + card H) := sum_le_sum fun v _ =>
        (Nat.mul_le_mul_left _ (count_mono2 fun j ⟨⟨h1, h2⟩, h3⟩ =>
          ⟨⟨h1, h3⟩, by simpa [h1, h3] using h2⟩)).trans (count_rank_mod_le (fun j => a j = u ∧ b j = v) _ i)
    _ = _ := by simp [sum_add_distrib]

lemma exists_balanced_coloring2 [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * countSatisfying (fun e => p e = u ∧ c e.1 = w) ≤ countSatisfying (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨growthRate (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have := count_rank_mod_fiber_le (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have := count_rank_mod_fiber_le (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (b := p (_, true) = p (_, true))] at this
  simp only [count_prod_bool, Equiv.symm_apply_eq, Fin.ext_iff] at *
  nlinarith

lemma exists_injective_shift_slots [AddCommGroup H] {r β : ℕ} {p c : E → H}
    (h : ∀ u w, countSatisfying (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β,
      (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  have hσ : ∀ e, growthRate (fun i => p i = p e ∧ c i = c e) e < r * β := fun e =>
    (rank_lt_card ⟨rfl, rfl⟩).trans_le (h _ _)
  refine ⟨fun e => let σ := finProdFinEquiv.symm ⟨_, hσ e⟩; ((σ.1, c e - p e), σ.2),
    fun e e' he => ?_, fun e => by simp⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := he
  rw [hp, sub_left_inj] at hc
  have k := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
  simp only [hp, hc] at k
  exact rank_injective ⟨hp, hc⟩ ⟨rfl, rfl⟩ k

lemma exists_mul_between (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  have := Nat.lt_mul_div_succ M (Nat.mul_pos hh hβ)
  exact ⟨M / (h * β) + 1, by nlinarith, by nlinarith [Nat.mul_div_le M (h * β)]⟩

lemma square_budget_bound {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) := by
  calc _ = h * (r * h) ^ 2 * (ld * d) ^ 2 := by ring
    _ ≤ h * (r * h) ^ 2 * (C * β) ^ 2 := by gcongr
    _ = C ^ 2 * h * (h * (r * β)) ^ 2 := by ring
    _ ≤ C ^ 2 * h * (2 * (M ^ 2 + t ^ 2)) := by
      gcongr; exact (pow_le_pow_left₀ (Nat.zero_le _) hr 2).trans add_sq_le
    _ = _ := by ring

lemma sum_sq_count_cond_le (a b : J → H) : ∑ u, countSatisfying (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, countSatisfying (a · = u) ^ 2 + ∑ u, countSatisfying (b · = u) ^ 2) := by
  simp only [count_prod_bool, cond_true, cond_false]
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun u _ => add_sq_le

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.TranslationRoutingExistence
