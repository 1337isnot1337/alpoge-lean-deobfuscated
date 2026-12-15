/- Reading edition
Shows that among k consecutive terms of an arithmetic progression with step coprime to q,
the number divisible by q lies between ⌊k/q⌋ and ⌊k/q⌋ + 1.
-/

module
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions

@[expose] public section

namespace ArithmeticResults

private theorem progression_dvd_count_eq_div_add_ite {q d : ℕ} (n k : ℕ) (hq : 0 < q) (hqCoprimeD : q.Coprime d) :
    ∃ c : ℕ, ((Finset.range k).filter (fun i => q ∣ n + i * d)).card =
      k / q + if c % q < k % q then 1 else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨((-(n : ZMod q)) * ↑(ZMod.unitOfCoprime d hqCoprimeD.symm)⁻¹).val, ?_⟩
  rw [← Nat.count_modEq_card k hq, Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Units.eq_mul_inv_iff_mul_eq,
    ZMod.coe_unitOfCoprime, eq_neg_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [add_comm]

theorem progression_dvd_count_le_div_add_one {q d : ℕ} (n k : ℕ) (hq : 0 < q) (hqCoprimeD : q.Coprime d) :
    ((Finset.range k).filter (fun i => q ∣ n + i * d)).card ≤ k / q + 1 := by
  obtain ⟨c, hc⟩ := progression_dvd_count_eq_div_add_ite n k hq hqCoprimeD
  rw [hc]
  split_ifs <;> omega

theorem div_le_progression_dvd_count {q d : ℕ} (n k : ℕ) (hq : 0 < q) (hqCoprimeD : q.Coprime d) :
    k / q ≤ ((Finset.range k).filter (fun i => q ∣ n + i * d)).card := by
  obtain ⟨c, hc⟩ := progression_dvd_count_eq_div_add_ite n k hq hqCoprimeD
  rw [hc]
  exact Nat.le_add_right _ _

end ArithmeticResults
