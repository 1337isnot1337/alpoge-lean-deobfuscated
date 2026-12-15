/- Reading edition
P.M75221 · How does abc bound m when n! + 1 = m²?

Assume the abc inequality for coprime positive integers, with some ε > 0 and constant K. For
every solution of n! + 1 = m² in natural numbers the result is m ≤ 2K · 4^(n(1 + ε)).

First, m is odd (source lines 12–18). If m were even, n! + 1 would be divisible by 4. For n ≥ 2
it is odd, and for n ≤ 1 it equals 2. With m = 2k + 1 the equation becomes n! = 4k(k + 1), and
k > 0 because n! ≠ 0 (lines 19–21). For 5! + 1 = 11² this reads 120 = 4 · 5 · 6.

Now apply abc to the coprime triple k + 1 = (k + 1) (line 29). The product k(k + 1) divides n!,
so its radical is at most rad(n!), and this is at most 4ⁿ by P.M30532 (lines 26–28). Hence
k + 1 ≤ K · 4^(n(1 + ε)), and m = 2k + 1 ≤ 2(k + 1) gives the claim (line 40).

Here the radical is bounded by 4ⁿ alone, without a factor m. So P.M32910 can work with this
estimate for a single ε of any size.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem factorial_succ_sq_form {n m : ℕ} (h : n.factorial + 1 = m ^ 2) :
    ∃ k : ℕ, 0 < k ∧ m = 2 * k + 1 ∧ n.factorial = 4 * (k * (k + 1)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h' : n.factorial + 1 = 4 * k ^ 2 := by rw [h]; ring
    rcases le_or_gt n 1 with hn | hn
    · have := Nat.factorial_eq_one.2 hn
      omega
    · have := Nat.dvd_factorial two_pos hn
      omega
  · refine ⟨k, Nat.pos_of_ne_zero fun hk => Nat.factorial_ne_zero n ?_, rfl, by nlinarith [h]⟩
    subst hk
    simpa using h

theorem factorial_succ_square_consequence : FactorialSquareBoundOfNaturalAbc := by
  rintro ⟨-, -, -, hdvd⟩ hprim ε K hε habc n m h
  obtain ⟨k, hk, rfl, hfac⟩ := factorial_succ_sq_form h
  have hRadLePow : abcRadical (k * 1 * (k + 1)) ≤ 4 ^ n := by
    exact (hdvd _ _ ⟨4, by rw [hfac]; ring⟩ (Nat.factorial_ne_zero n)).trans
      (hprim _ _ (Nat.factorial_ne_zero n) fun p hp hpn => hp.dvd_factorial.1 hpn)
  have hab := habc k 1 (k + 1) hk one_pos (Nat.coprime_one_right k) rfl
  have hRadPowLe : (abcRadical (k * 1 * (k + 1)) : ℝ) ^ (1 + ε) ≤ (4 : ℝ) ^ ((n : ℝ) * (1 + ε)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (mod_cast hRadLePow) (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hK).le
      (Real.rpow_nonneg (Nat.cast_nonneg (abcRadical (k * 1 * (k + 1)))) (1 + ε))
    push_cast at hab
    linarith
  push_cast at hab ⊢
  nlinarith [mul_le_mul_of_nonneg_left hRadPowLe hK]

end ArithmeticResults
