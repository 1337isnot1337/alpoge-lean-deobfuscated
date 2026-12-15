/- Reading edition
Bounds the 2-adic valuation of descending factorials from above and uses binary digit sums
to bound the valuation of ordinary factorials from below.
-/

module
public import P.Consequences.S.SuccessorCoprimalityAndFactorialProducts

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem padic_val_two_desc_factorial_le {n m : ℕ} (hm : m ≤ n) :
    padicValNat 2 (n.descFactorial m) ≤ m + Nat.log 2 n := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_pos hm).ne']
  have h1 := sub_one_mul_padicValNat_factorial (p := 2) m
  have h2 := Nat.factorization_choose_le_log (p := 2) (n := n) (k := m)
  rw [Nat.factorization_def _ Nat.prime_two] at h2
  norm_num at h1
  omega

private theorem binary_digit_sum_le_log_add_one (a : ℕ) : (Nat.digits 2 a).sum ≤ Nat.log 2 a + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rw [← Nat.length_digits 2 a (by norm_num) ha.ne']
  have h : ∀ d ∈ Nat.digits 2 a, d ≤ 1 := fun d hd =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by norm_num) hd)
  simpa using List.sum_le_length_nsmul _ 1 h

theorem le_padic_val_two_factorial_add_log (a : ℕ) : a ≤ padicValNat 2 a.factorial + Nat.log 2 a + 1 := by
  have h1 := sub_one_mul_padicValNat_factorial (p := 2) a
  have h2 := binary_digit_sum_le_log_add_one a
  norm_num at h1
  omega

end ArithmeticResults
