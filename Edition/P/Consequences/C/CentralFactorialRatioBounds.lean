/- Reading edition
Bounds k! divided by the square of (k/2)! by (k+1)2^k, and bounds 2^k by 2(k+1) times two
to the 2-adic valuation of k!.
-/

module
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions

@[expose] public section

namespace ArithmeticResults

theorem factorial_div_half_factorial_sq_le (k : ℕ) :
    Nat.factorial k / Nat.factorial (k / 2) ^ 2 ≤ (k + 1) * 2 ^ k := by
  set m := k / 2 with hm
  have hAuxBound6 : m ≤ k := Nat.div_le_self k 2
  have hfac : (k - m).factorial ≤ (k + 1) * m.factorial :=
    calc (k - m).factorial ≤ (m + 1).factorial := Nat.factorial_le (by omega)
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ ≤ (k + 1) * m.factorial := Nat.mul_le_mul_right _ (by omega)
  apply Nat.div_le_of_le_mul
  rw [← Nat.choose_mul_factorial_mul_factorial hAuxBound6]
  calc k.choose m * m.factorial * (k - m).factorial
      ≤ 2 ^ k * m.factorial * ((k + 1) * m.factorial) := by
        gcongr
        exact Nat.choose_le_two_pow k m
    _ = m.factorial ^ 2 * ((k + 1) * 2 ^ k) := by ring

theorem two_pow_le_two_adic_factorial (k : ℕ) :
    2 ^ k ≤ 2 * (k + 1) * 2 ^ (Nat.factorial k).factorization 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set s := (Nat.digits 2 k).sum
  have hWitness : padicValNat 2 k.factorial = k - s := by
    simpa using sub_one_mul_padicValNat_factorial (p := 2) k
  have hsk : s ≤ k := Nat.digit_sum_le 2 k
  have hlen : s ≤ Nat.log 2 k + 1 := by
    rw [← Nat.length_digits 2 k (by norm_num) hk.ne']
    simpa using List.sum_le_length_nsmul (Nat.digits 2 k) 1
      fun x hx => Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
  have hPowBound8 : 2 ^ s ≤ 2 * k :=
    calc 2 ^ s ≤ 2 ^ (Nat.log 2 k + 1) := Nat.pow_le_pow_right (by norm_num) hlen
      _ = 2 * 2 ^ Nat.log 2 k := by ring
      _ ≤ 2 * k := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hk.ne')
  rw [Nat.factorization_def _ Nat.prime_two, hWitness]
  calc 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hsk]
    _ ≤ 2 ^ (k - s) * (2 * k) := Nat.mul_le_mul_left _ hPowBound8
    _ = 2 * k * 2 ^ (k - s) := by ring
    _ ≤ 2 * (k + 1) * 2 ^ (k - s) := by gcongr; omega

end ArithmeticResults
