/- Reading edition
P.M41851 · Why does every late Fibonacci number have a large simple prime?

Call a prime simple for m if it divides m exactly once. Suppose no prime above y is simple
for m, and let P be the gcd of m and the product of all primes up to y. Multiplying m by P
repairs every simple prime, so each prime dividing m · P divides it at least twice. Hence
rad(m)² ≤ m · P ≤ m · 4^y (source lines 18–34).

For F = Fₙ and R = rad F the abc input at ε = 1/6 is F² ≤ 4K (30 F R)^(7/6). Its twelfth
power is F²⁴ ≤ (4K)¹² 30¹⁴ F¹⁴ R¹⁴, and R¹⁴ ≤ F⁷ · 4^(7y). Cancelling F²¹ leaves
F³ ≤ 2^(106 + 12 log₂ K + 14y), with log₂ rounded down (lines 46–60). For a general ε the
same substitution leaves the power F^((1 − 3ε)/2), so ε < 1/3 is what this argument needs.

On the other side 2^m ≤ F₂ₘ₊₁ (lines 10–16). For n ≥ 80 + 8 log₂ K + 10y this gives
F³ ≥ 2^(117 + 12 log₂ K + 15y), a contradiction (lines 41–42 and 61–63).
-/

module
public import P.Consequences.E.EffectiveArithmeticCorollaryFramework

public section

namespace ArithmeticResults.EffectiveArithmeticCorollaries

open StatementData

private theorem two_pow_le_fib_odd (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Nat.fib (2 * m + 1) ≤ Nat.fib (2 * m + 1 + 1) := Nat.fib_le_fib_succ
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Nat.fib_add_two, pow_succ]
    omega

private theorem radical_sq_le_mul_four_pow {m y : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ^ 2 ∣ m → p ≤ y) : abcRadical m ^ 2 ≤ m * 4 ^ y := by
  set P := Nat.gcd m (primorial y) with hP
  have hP0 : 0 < P := Nat.gcd_pos_of_pos_left _ hm
  have hAdmissible : IsKFull 2 (m * P) := by
    refine ⟨by positivity, fun l hl hlm => ?_⟩
    have hl' : l ∣ m := (hl.dvd_mul.1 hlm).elim id fun h' => h'.trans (Nat.gcd_dvd_left _ _)
    by_cases hsq : l ^ 2 ∣ m
    · exact hsq.mul_right _
    · rw [sq]
      refine mul_dvd_mul hl' (Nat.dvd_gcd hl' (Finset.dvd_prod_of_mem _ ?_))
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (h l hl hl' hsq)), hl⟩
  calc abcRadical m ^ 2 ≤ abcRadical (m * P) ^ 2 :=
        Nat.pow_le_pow_left (naturalRadical_properties.2.2.2 _ _ (dvd_mul_right _ _) hAdmissible.1.ne') 2
    _ ≤ m * P := radical_pow_le_of_multiplicity 2 _ hAdmissible
    _ ≤ m * 4 ^ y := Nat.mul_le_mul_left m
        ((Nat.gcd_le_right _ (primorial_pos y)).trans (primorial_le_four_pow y))

theorem fibonacci_simple_prime_reduction : FibonacciSimplePrimeReduction := by
  intro K hK y n hn
  by_contra hcon
  have hF : 0 < Nat.fib n := Nat.fib_pos.2 (by omega)
  have hBound := radical_sq_le_mul_four_pow (y := y) hF fun p hp h1 h2 => not_lt.1 fun h3 => hcon ⟨p, hp, h3, h1, h2⟩
  have hFibLower : 2 ^ (39 + 4 * Nat.log 2 K + 5 * y) ≤ Nat.fib n :=
    (two_pow_le_fib_odd _).trans (Nat.fib_mono (by omega))
  have hKn := hK n (by omega)
  generalize Nat.fib n = F at hF hBound hFibLower hKn
  generalize abcRadical F = R at hBound hKn
  have hFSqLe : (F ^ 2) ^ 6 ≤ (4 * K) ^ 6 * (30 * F * R) ^ 7 := by
    have h1 := pow_le_pow_left₀ (by positivity) hKn 6
    rw [mul_pow (4 * (K : ℝ)), ← Real.rpow_natCast (_ ^ (1 + 1 / (((5 : ℕ) : ℝ) + 1))),
      ← Real.rpow_mul (by positivity), show (1 + 1 / (((5 : ℕ) : ℝ) + 1)) * ((6 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hK2 : K ≤ 2 ^ (Nat.log 2 K + 1) := (Nat.lt_pow_succ_log_self (by norm_num) K).le
  have h3 : F ^ 21 * F ^ 3 ≤ F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
    calc F ^ 21 * F ^ 3 = ((F ^ 2) ^ 6) ^ 2 := by ring
      _ ≤ ((4 * K) ^ 6 * (30 * F * R) ^ 7) ^ 2 := Nat.pow_le_pow_left hFSqLe 2
      _ = (4 * K) ^ 12 * 30 ^ 14 * F ^ 14 * (R ^ 2) ^ 7 := by ring
      _ ≤ (4 * 2 ^ (Nat.log 2 K + 1)) ^ 12 * 32 ^ 14 * F ^ 14 * (F * 4 ^ y) ^ 7 := by gcongr; norm_num
      _ = F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
        rw [show (4 : ℕ) ^ y = 2 ^ y * 2 ^ y from mul_pow 2 2 y]
        ring
  have h4 := (Nat.pow_le_pow_left hFibLower 3).trans (Nat.le_of_mul_le_mul_left h3 (by positivity))
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by norm_num)] at h4
  omega

end ArithmeticResults.EffectiveArithmeticCorollaries
