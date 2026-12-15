/- Reading edition
Shows that summing a bounded natural or real valued function over a range of bounded
length again satisfies the shift chain growth condition.
-/

import P.Vojta.B.BoundedRealsWithInverseSize

noncomputable section

namespace ArithmeticCore.Vojta.BoundedSums

variable {α : Type} [HasSize α]

theorem shift_chain_condition_sum_range_nat {f : α × ℕ → ℕ} {n : α → ℕ} (hf : ShiftChainCondition f) (hn : ShiftChainCondition n) :
    ShiftChainCondition fun a => ∑ s ∈ Finset.range (n a), f (a, s) := by
  obtain ⟨B, c, m, b⟩ := hf
  have baseSpan_pow_le_heightBound := ShiftChainCondition.of_computable c
  refine ShiftChainCondition.of_le2 (g := fun a => n a * B (sz a + n a)) (by fun_prop) fun a => ?_
  refine (Finset.sum_le_card_nsmul _ _ (B (sz a + n a)) fun s hs => (b (a, s)).trans (m ?_)).trans (by simp)
  exact Nat.add_le_add_left (Finset.mem_range.1 hs).le _

theorem shift_chain_condition_sum_range_real {f : α × ℕ → ℝ} {n : α → ℕ} (hf : ShiftChainCondition f) (hn : ShiftChainCondition n) :
    ShiftChainCondition fun a => ∑ s ∈ Finset.range (n a), f (a, s) :=
  (shift_chain_condition_sum_range_nat hf.size hn).nat_cast_real.of_abs_le3 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun s _ => abs_le_sz _)

end ArithmeticCore.Vojta.BoundedSums
