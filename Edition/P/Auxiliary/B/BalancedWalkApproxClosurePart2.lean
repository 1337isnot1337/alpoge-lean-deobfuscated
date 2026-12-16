/- Reading edition
Defines balanced walks on an additive group, constructs them over binary vectors, and uses
them to prove the approximate closure property with constant 4000 + 4000·C².
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2
public import Q.SpecialSubvarieties.E.ExpanderRoutingWiringConstruction
import P.Auxiliary.B.BalancedColoringCountBoundsPart2
import P.Auxiliary.E.EqualityGadgetShiftRouting

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open TranslationRoutingExistence

private def hasBalancedWalk {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H)
    (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, countSatisfying fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, countSatisfying (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * countSatisfying (pos m · = v) ^ 2 ≤ 1000 * ∑ u, countSatisfying (loc · = u) ^ 2 + c₀

private lemma exists_balanced_walk {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → BinaryVector k) (m c₀ : ℕ), hasBalancedWalk g m c₀ := by
  obtain ⟨g, m, C, hC⟩ := @Wiring2.wiring_construction ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, C, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hC E loc
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by simpa only [count_eq_card_filter] using h2)
  · simpa [count_eq_card_filter] using h3 v

private lemma routing_of_walk {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {g : G → H} {m c₀ : ℕ} (hb : hasBalancedWalk g m c₀) {C d β ld : ℕ} (hβ : 0 < β)
    (hC : ld * d ≤ C * β) :
    HasBoundedTranslationRouting (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  have hH : 0 < card H := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (card H * card H) + card H * β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * m + 9 + card H * (t + 2) + 2 * c₀ +
    C ^ 2 * (2 * c₀ + 2 * (card H * t ^ 2)) := ⟨_, rfl⟩
  refine ⟨c, fun J _ a b => ?_⟩
  have hCardSumBound : (8 * m + 9) * (card J + 1) + card H * (t + 2) * (card J + 1) ≤
      c * (card J + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have mul_le_scaled_pow_add : ∀ p : J × Bool → Prop, countSatisfying p ≤ card J * 2 := fun p => by
    unfold countSatisfying; exact (card_filter_le _ _).trans_eq (by simp)
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  beta_reduce at h2 h3
  obtain ⟨cc, hcc⟩ := exists_balanced_coloring2 (pos m)
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun u => countSatisfying (pos m · = u)) univ_nonempty
  obtain ⟨r, hr1, hRBound⟩ := exists_mul_between (countSatisfying (pos m · = v₀) + 2 * (card H * card H)) hH hβ
  obtain ⟨s, inj, hs⟩ := exists_injective_shift_slots (r := r) (p := pos m) (c := fun e => cc e.1) fun u w =>
    Nat.le_of_mul_le_mul_left
      (((hcc u w).trans (by have := hv₀ u (mem_univ _); omega)).trans hr1) hH
  have hX : card H * (r * β) ≤ countSatisfying (pos m · = v₀) + t := by omega
  have hCardHMulRBetaBound : card H * (r * β) ≤ card J * 2 + t := hX.trans (by have := mul_le_scaled_pow_add (pos m · = v₀); omega)
  have hS := sum_sq_count_cond_le a b
  refine ⟨r, fun p => ∑ i : Fin m, countSatisfying fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_,
    ?_, fun 𝓦 Λ cl hLambdaCondition => ?_⟩
  · have := (Nat.le_mul_of_pos_right r hβ).trans ((Nat.le_mul_of_pos_left _ hH).trans hCardHMulRBetaBound)
    nlinarith [Nat.le_mul_of_pos_left t hH, Nat.zero_le (card H * (t + 2) * card J)]
  · refine (sum_le_sum fun i _ => mul_le_scaled_pow_add _).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * card J), Nat.zero_le (card H * (t + 2) * (card J + 1))]
  · dsimp only
    have k := square_budget_bound (M := countSatisfying (pos m · = v₀)) hC hX
    have hWeightedSqBound : C ^ 2 * (2 * (card H * countSatisfying (pos m · = v₀) ^ 2) + 2 * (card H * t ^ 2)) ≤
        C ^ 2 * (4000 * (∑ u, countSatisfying (a · = u) ^ 2 + ∑ u, countSatisfying (b · = u) ^ 2) +
          (2 * c₀ + 2 * (card H * t ^ 2))) :=
      Nat.mul_le_mul_left _ (by have := h3 v₀; omega)
    nlinarith [Nat.zero_le (card H * (t + 2)), Nat.zero_le m]
  · have hw := stepwise_shift_realizable (𝓦 := 𝓦) g h1 m
    rw [h0] at hw
    obtain ⟨f, hf, he⟩ := exists_equality_gadget (c := cc) hw inj hs cl hLambdaCondition
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, he⟩
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (card H) hCardHMulRBetaBound, Nat.zero_le (card H * t * card J)]

theorem routing_exists : TranslationRoutingExistence := fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => by
  obtain ⟨g, m, c₀, hb⟩ := exists_balanced_walk hk
  exact ⟨_, routing_of_walk hb hβ hC⟩⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
