/- Reading edition
P.M66015 · Why do infinitely many primes divide some Fibonacci number exactly once?

Suppose there were only finitely many such primes, and let P be their product. If a prime
divides F = Fₙ exactly once, it divides P. So every prime dividing F · P² divides it at
least twice (source lines 16–24), and the hypothesis on 2-full numbers gives
rad(F)² ≤ F · P² (lines 33–39).

The second hypothesis, with δ = 1/4, is rad(F) ≥ c F^(3/4) for some c > 0. Its fourth power
gives c⁴ F³ ≤ rad(F)⁴ ≤ F² P⁴, so c⁴ F ≤ P⁴ for every n ≥ 1 (lines 31–52). This is impossible
because Fₙ is unbounded (lines 53–59).

The exponent 3/4 could be any θ > 1/2. The same step then bounds F^(4θ − 2) by a constant.
At θ = 1/2 nothing is left, and squares of primes show why: rad(p²) = (p²)^(1/2), but no
prime divides p² exactly once.

The radical bound is a hypothesis here. P.M79643 and P.M24302 derive it from abc, starting
with the identity L² − 5F² = 4(−1)ⁿ for L = Fₙ + 2Fₙ₋₁. The gcd of L² and 5F² divides 4.
It equals 4 when 3 ∣ n because L and F are then both even. Otherwise both are odd and the gcd is 1.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma natural_radical_pos2 (m : ℕ) : 0 < abcRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radical_dvd_radical2 {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : abcRadical m ∣ abcRadical n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

private lemma isFull_mul_sq_of_simple_dvd {m P : ℕ} (hm : 0 < m) (hP : 0 < P)
    (h : ∀ l : ℕ, l.Prime → l ∣ m → ¬ l ^ 2 ∣ m → l ∣ P) : IsKFull 2 (m * P ^ 2) := by
  refine ⟨by positivity, fun l hl hlm => ?_⟩
  by_cases hlDvdP : l ∣ P
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hlDvdP 2) m
  · have hl' : l ∣ m := (hl.dvd_mul.1 hlm).resolve_right fun h' => hlDvdP (hl.dvd_of_dvd_pow h')
    by_cases hsq : l ^ 2 ∣ m
    · exact Dvd.dvd.mul_right hsq _
    · exact absurd (h l hl hl' hsq) hlDvdP

theorem simple_primes_of_radical_lower : SimpleFibPrimesOfRadicalLower := by
  intro hHyp hAux hfin
  set P := ∏ p ∈ hfin.toFinset, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hfin.mem_toFinset.1 hp).1.pos
  obtain ⟨c, hc, hcF⟩ := hAux (1 / 4) (by norm_num)
  have key (n : ℕ) (hn : 1 ≤ n) : c ^ 4 * (Nat.fib n : ℝ) ≤ (P : ℝ) ^ 4 := by
    have hm : 0 < Nat.fib n := Nat.fib_pos.2 hn
    have hNotPow : IsKFull 2 (Nat.fib n * P ^ 2) := isFull_mul_sq_of_simple_dvd hm hP fun l hl hlm hsq =>
      Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨hl, n, hlm, hsq⟩)
    have hle : abcRadical (Nat.fib n) ^ 2 ≤ Nat.fib n * P ^ 2 :=
      (Nat.pow_le_pow_left (Nat.le_of_dvd (natural_radical_pos2 _)
        (radical_dvd_radical2 (dvd_mul_right _ _) hNotPow.1.ne')) 2).trans (hHyp 2 _ hNotPow)
    have hle' : ((abcRadical (Nat.fib n) : ℕ) : ℝ) ^ 2 ≤ (Nat.fib n : ℝ) * (P : ℝ) ^ 2 := by
      exact_mod_cast hle
    have hBoundF := hcF n hn
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hBoundF
    have hx : ((Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (Nat.fib n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hm' : (0 : ℝ) < (Nat.fib n : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hm'
    calc (Nat.fib n : ℝ) ^ 2 * (c ^ 4 * Nat.fib n)
        = (c * (Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by rw [mul_pow, hx]; ring
      _ ≤ ((abcRadical (Nat.fib n) : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hBoundF 4
      _ = (((abcRadical (Nat.fib n) : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.fib n : ℝ) * (P : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
      _ = (Nat.fib n : ℝ) ^ 2 * (P : ℝ) ^ 4 := by ring
  set N := ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ + 1
  have hN : (P : ℝ) ^ 4 / c ^ 4 < Nat.fib (N + 2) := by
    calc (P : ℝ) ^ 4 / c ^ 4 ≤ ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ := Nat.le_ceil _
      _ < N := by simp [N]
      _ ≤ Nat.fib (N + 2) := by exact_mod_cast Nat.fib_add_two_strictMono.id_le N
  rw [div_lt_iff₀ (by positivity), mul_comm] at hN
  linarith [key (N + 2) (by omega)]

end ArithmeticResults
