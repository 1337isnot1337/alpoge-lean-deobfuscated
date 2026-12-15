/- Reading edition
Defines the product of the largest powers at most H of primes up to √H and bounds it by H
raised to the integer square root of H.
-/

module
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions

@[expose] public section

namespace ArithmeticResults

def smallPrimePowerProduct (H : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (Nat.sqrt H + 1)).filter Nat.Prime, p ^ Nat.log p H

theorem small_prime_power_product_le (H : ℕ) : smallPrimePowerProduct H ≤ H ^ Nat.sqrt H := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [smallPrimePowerProduct]
  set s := (Finset.range (Nat.sqrt H + 1)).filter Nat.Prime with hs
  have hcard : s.card ≤ Nat.sqrt H := by
    have hsub : s ⊆ Finset.Ico 2 (Nat.sqrt H + 1) := by
      intro p hp
      rw [hs, Finset.mem_filter, Finset.mem_range] at hp
      exact Finset.mem_Ico.2 ⟨hp.2.two_le, hp.1⟩
    calc s.card ≤ (Finset.Ico 2 (Nat.sqrt H + 1)).card := Finset.card_le_card hsub
      _ = Nat.sqrt H + 1 - 2 := Nat.card_Ico _ _
      _ ≤ Nat.sqrt H := by omega
  calc smallPrimePowerProduct H ≤ H ^ s.card :=
        Finset.prod_le_pow_card _ _ _ fun p _ => Nat.pow_log_le_self p hH.ne'
    _ ≤ H ^ Nat.sqrt H := Nat.pow_le_pow_right hH hcard

end ArithmeticResults
