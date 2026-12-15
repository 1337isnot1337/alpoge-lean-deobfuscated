/- Reading edition
P.M79643 · How does abc bound F² by a power of F · rad F?

For n ≥ 1 put F = Fₙ and L = Fₙ + 2Fₙ₋₁, the Lucas number. Then L² − 5F² = 4(−1)ⁿ, so
L², −5F² and −4(−1)ⁿ are nonzero integers with sum zero (source lines 31–44). Line 45
applies the integer abc inequality with the given pair ε, K.

Common factor. Let g = gcd(L², 5F²). It divides the third term, so g ∣ 4 (lines 46–53).
Only g = 1 and g = 4 occur. Since L + F = 2Fₙ₊₁, the numbers L and F have the same parity.
If both are odd, g is an odd divisor of 4, so g = 1. If both are even, 4 divides L² and
5F², so g = 4. The second case happens exactly when 3 ∣ n. For n = 5 the triple is
121 + 4 = 125 with g = 1. For n = 12 it is 103684 = 103680 + 4 with g = 4, and dividing
by 4 gives 25921 = 25920 + 1. The proof uses only g ≤ 4. The factor g stands outside the
power in the abc inequality, so it changes the constant and not the exponent.

Radical. After division by g the product of the three terms divides 5(2LF)² up to sign.
Its radical is at most 10 · L · rad F, and L ≤ 3F gives 30 · F · rad F (lines 54–70).
Nothing is known about the primes of L, so rad L is bounded by L itself. This uses up one
of the two powers of F on the left. The other one has to come from rad F.

Lines 71–88 compare F² with the largest term and collect the constants:
F² ≤ 4K (30 F rad F)^(1 + ε).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma two_mul_fib_add_two_sub_fib_succ (m : ℕ) :
    2 * (Nat.fib (m + 2) : ℤ) - Nat.fib (m + 1) = ((Nat.fib (m + 1) + 2 * Nat.fib m : ℕ) : ℤ) := by
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma radical_lucas_fib_product_sq_le (hRadical17 : NaturalRadicalProperties) {L F : ℕ} (hL : 0 < L) :
    abcRadical ((L * F * 2) ^ 2 * 5) ≤ 10 * L * abcRadical F := by
  obtain ⟨hmul, hRadProp, hle, -⟩ := hRadical17
  calc abcRadical ((L * F * 2) ^ 2 * 5) ≤ abcRadical ((L * F * 2) ^ 2) * abcRadical 5 := hmul _ _
    _ = abcRadical (L * F * 2) * abcRadical 5 := by rw [hRadProp _ 2 two_pos]
    _ ≤ abcRadical L * abcRadical F * abcRadical 2 * abcRadical 5 := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ L * abcRadical F * 2 * 5 := by
        gcongr
        exacts [hle L hL, hle 2 two_pos, hle 5 (by norm_num)]
    _ = 10 * L * abcRadical F := by ring

theorem fibonacci_bound_of_integer_abc : FibonacciBoundOfIntegerAbc := by
  intro hRadical17 hSuccStep2 ε K hε hK n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set F := Nat.fib (m + 1)
  set L := Nat.fib (m + 1) + 2 * Nat.fib m
  have hF : 0 < F := Nat.fib_pos.2 (Nat.succ_pos m)
  have hL : 0 < L := by omega
  have hLLe : L ≤ 3 * F := by
    have := Nat.fib_le_fib_succ (n := m)
    omega
  have hLucasIdentity : (L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2) + -(4 * (-1) ^ (m + 1)) = 0 := by
    have := hSuccStep2 (m + 1)
    rw [two_mul_fib_add_two_sub_fib_succ] at this
    linear_combination this
  have hb : -(5 * (F : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hc : -(4 * (-1 : ℤ) ^ (m + 1)) ≠ 0 := by simp
  have hbound := hK _ _ _ hLucasIdentity (by positivity) hb hc
  set g := Int.gcd ((L : ℤ) ^ 2) (-(5 * (F : ℤ) ^ 2))
  have hgDvd : (g : ℤ) ∣ -(4 * (-1) ^ (m + 1)) := by
    have : -(4 * (-1 : ℤ) ^ (m + 1)) = -((L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2)) := by linarith
    rw [this]
    exact (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)).neg_right
  have hgLe : g ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 hgDvd)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  set q := (L : ℤ) ^ 2 / g * (-(5 * (F : ℤ) ^ 2) / g) * (-(4 * (-1) ^ (m + 1)) / g)
  have hrq : integerRadical q ≤ 30 * F * abcRadical F := by
    have hq : q ∣ (((L * F * 2) ^ 2 * 5 : ℕ) : ℤ) * (-1) ^ (m + 1) := by
      have ha : (g : ℤ) ∣ (L : ℤ) ^ 2 := Int.gcd_dvd_left _ _
      have hb' : (g : ℤ) ∣ -(5 * (F : ℤ) ^ 2) := Int.gcd_dvd_right _ _
      have h := mul_dvd_mul (mul_dvd_mul (Int.ediv_dvd_of_dvd ha) (Int.ediv_dvd_of_dvd hb'))
        (Int.ediv_dvd_of_dvd hgDvd)
      convert h using 1
      push_cast
      ring
    have hqDvd : q.natAbs ∣ (L * F * 2) ^ 2 * 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hq
    calc integerRadical q = abcRadical q.natAbs := rfl
      _ ≤ abcRadical ((L * F * 2) ^ 2 * 5) := hRadical17.2.2.2 _ _ hqDvd (by positivity)
      _ ≤ 10 * L * abcRadical F := radical_lucas_fib_product_sq_le hRadical17 hL
      _ ≤ 10 * (3 * F) * abcRadical F := by gcongr
      _ = 30 * F * abcRadical F := by ring
  have hmax : (((F : ℤ) ^ 2 : ℤ) : ℝ) ≤
      ((max |(L : ℤ) ^ 2| (max |-(5 * (F : ℤ) ^ 2)| |-(4 * (-1 : ℤ) ^ (m + 1))|) : ℤ) : ℝ) := by
    refine Int.cast_le.2 (le_max_of_le_right (le_max_of_le_left ?_))
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * g * (integerRadical q : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (by positivity)
    have : (0 : ℝ) < (((F : ℤ) ^ 2 : ℤ) : ℝ) := by positivity
    linarith
  calc (F : ℝ) ^ 2 = (((F : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ K * g * (integerRadical q : ℝ) ^ (1 + ε) := hmax.trans hbound
    _ ≤ K * 4 * ((30 * F * abcRadical F : ℕ) : ℝ) ^ (1 + ε) := by
        gcongr
        exact_mod_cast hgLe
    _ = 4 * K * (30 * (F : ℝ) * abcRadical F) ^ (1 + ε) := by push_cast; ring

end ArithmeticResults
