/- Reading edition
Adjoins a root of X² − X − 1 modulo a prime, expresses its powers through Fibonacci
numbers and computes its pth power for odd primes.
-/

module
public import P.Arithmetic.F.FibonacciPrimitivePrimeCountingFramework
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

namespace FibonacciPrimeCongruence

open Polynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev fibPolynomial : (ZMod p)[X] := X ^ 2 - X - 1

abbrev FibRootAlgebra : Type := AdjoinRoot (fibPolynomial p)

lemma fibPolynomial_natDegree : (fibPolynomial p).natDegree = 2 := by
  unfold fibPolynomial
  compute_degree!

lemma fibPolynomial_degree : (fibPolynomial p).degree = 2 := by
  unfold fibPolynomial
  compute_degree!

lemma root_sq_eq_root_add_one : (AdjoinRoot.root (fibPolynomial p)) ^ 2 = AdjoinRoot.root (fibPolynomial p) + 1 := by
  have h := AdjoinRoot.eval₂_root (fibPolynomial p)
  simp only [fibPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma root_pow_succ_eq_fib (n : ℕ) : (AdjoinRoot.root (fibPolynomial p)) ^ (n + 1) =
    (Nat.fib (n + 1) : FibRootAlgebra p) * AdjoinRoot.root (fibPolynomial p) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n + 1) : FibRootAlgebra p) * root_sq_eq_root_add_one p

lemma root_linear_combination_eq_zero (a b : ZMod p)
    (h : AdjoinRoot.of (fibPolynomial p) a * AdjoinRoot.root (fibPolynomial p) +
      AdjoinRoot.of (fibPolynomial p) b = 0) : a = 0 ∧ b = 0 := by
  have hAuxBound6 : AdjoinRoot.mk (fibPolynomial p) (C a * X + C b) = 0 := by
    simpa [AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at hAuxBound6
  have hq : C a * X + C b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt hAuxBound6 ?_
    rw [fibPolynomial_degree]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have h0 := congrArg (coeff · 0) hq
  have h1 := congrArg (coeff · 1) hq
  simp at h0 h1
  exact ⟨h1, h0⟩

instance : Nontrivial (FibRootAlgebra p) :=
  AdjoinRoot.nontrivial _ (by rw [fibPolynomial_degree]; decide)

instance : CharP (FibRootAlgebra p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (FibRootAlgebra p)).injective p

lemma two_mul_root_pow_prime (hp2 : p ≠ 2) :
    2 * (AdjoinRoot.root (fibPolynomial p)) ^ p =
      1 + 5 ^ (p / 2) * (2 * AdjoinRoot.root (fibPolynomial p) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk : p = 2 * (p / 2) + 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hs : (2 * AdjoinRoot.root (fibPolynomial p) - 1) ^ 2 = 5 := by
    linear_combination 4 * root_sq_eq_root_add_one p
  have homogeneous_eq_span_variable_pow : (2 * AdjoinRoot.root (fibPolynomial p) - 1) ^ p =
      5 ^ (p / 2) * (2 * AdjoinRoot.root (fibPolynomial p) - 1) := by
    rw [(congrArg _ hpk : _ ^ p = _ ^ (2 * (p / 2) + 1)), pow_succ, pow_mul, hs]
  have h2 : (2 : FibRootAlgebra p) ^ p = 2 := by
    have h := congrArg (AdjoinRoot.of (fibPolynomial p)) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have hFrob2 := add_pow_char (1 : FibRootAlgebra p) (2 * AdjoinRoot.root (fibPolynomial p) - 1) p
  rw [one_pow, homogeneous_eq_span_variable_pow, show (1 : FibRootAlgebra p) + (2 * AdjoinRoot.root (fibPolynomial p) - 1) =
    2 * AdjoinRoot.root (fibPolynomial p) by ring, mul_pow, h2] at hFrob2
  exact hFrob2

end FibonacciPrimeCongruence

open FibonacciPrimeCongruence in
theorem fib_prime_congruence : FibonacciPrimeCongruence := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have hEvalMap6 := root_pow_succ_eq_fib p q
  rw [← hq] at hEvalMap6
  have hLin2 := root_linear_combination_eq_zero p (2 * Nat.fib p - 2 * 5 ^ (p / 2))
    (2 * Nat.fib q - 1 + 5 ^ (p / 2)) (by
      simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one]
      linear_combination two_mul_root_pow_prime p hp2 - 2 * hEvalMap6)
  have hTwoNeZero : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hA : (Nat.fib p : ZMod p) = 5 ^ (p / 2) :=
    mul_left_cancel₀ hTwoNeZero (by linear_combination hLin2.1)
  refine ⟨hA, ?_⟩
  have hFiberSum : Nat.fib (p + 1) = Nat.fib q + Nat.fib p := by
    rw [hq, Nat.fib_add_two]
  rw [hFiberSum, Nat.cast_add]
  linear_combination 2 * hA + hLin2.2

end ArithmeticCore.ExplicitTowerInstances
