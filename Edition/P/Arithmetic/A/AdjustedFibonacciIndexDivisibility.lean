/- Reading edition
Combines Fibonacci congruences with the residue criterion for five to establish
divisibility by primes other than two and five at the adjusted index.
-/

module
public import P.Arithmetic.F.FibonacciPrimitivePrimeCountingFramework
import Mathlib.NumberTheory.LegendreSymbol.Basic

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

namespace FibCongruencesToAdjustedDivisibility

private lemma prime_cast_ne_zero_of_ne {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hpn : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)

end FibCongruencesToAdjustedDivisibility

open FibCongruencesToAdjustedDivisibility in
theorem prime_dvd_fib_adjusted_of_congruences : FibCongruencesToAdjustedDivisibility := by
  intro hEq hPrimeProp p hp h2 h5
  have := Fact.mk hp
  obtain ⟨hF, hFibCong⟩ := hEq p hp h2
  have hTwoNeZero : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast prime_cast_ne_zero_of_ne hp Nat.prime_two h2
  have hFiveNeZero : (5 : ZMod p) ≠ 0 := by
    exact_mod_cast prime_cast_ne_zero_of_ne hp Nat.prime_five h5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hFibSucc : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] at h
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hFiveNeZero with hu | hu
  · have hMod7 : p % 5 = 1 ∨ p % 5 = 4 := (hPrimeProp p hp h2 h5).mp hu
    have hidx : fibPrimeIndex p = p - 1 := by simp [fibPrimeIndex, hMod7]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu] at hF hFibCong
    have hFibCast : (Nat.fib (p + 1) : ZMod p) = 1 := by
      have h : (2 : ZMod p) * Nat.fib (p + 1) = 2 * 1 := by rw [hFibCong]; ring
      exact mul_left_cancel₀ hTwoNeZero h
    rw [hFibSucc, Nat.cast_add, hF] at hFibCast
    simpa using hFibCast
  · have hFivePowNe : (5 : ZMod p) ^ (p / 2) ≠ 1 := by
      rw [hu]
      intro h
      apply hTwoNeZero
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [this, h, sub_self]
    have hMod7 : ¬ (p % 5 = 1 ∨ p % 5 = 4) := fun h => hFivePowNe ((hPrimeProp p hp h2 h5).mpr h)
    have hidx : fibPrimeIndex p = p + 1 := by simp [fibPrimeIndex, hMod7]
    rw [hidx, ← ZMod.natCast_eq_zero_iff]
    rw [hu, add_neg_cancel] at hFibCong
    exact (mul_eq_zero.mp hFibCong).resolve_left hTwoNeZero

end ArithmeticCore.ExplicitTowerInstances
