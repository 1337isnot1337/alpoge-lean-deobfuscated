import Notes.SimplePrimeDivisors.Proof
import P.Consequences.S.SimplePrimesFromRadicalLowerBound
import Mathlib.NumberTheory.PrimeCounting
import Lean

open ArithmeticResults StatementData SimplePrimeDivisors Filter

example : (type_of% @fibonacci) = (type_of% @simple_primes_of_radical_lower) := rfl

-- For the sequence of Fibonacci numbers, simplePrimes is the set in the source.
example : InfiniteSimpleFibonacciPrimeDivisors = (simplePrimes Nat.fib).Infinite := rfl

-- 2584 = 2³ · 17 · 19. The prime 2 is the only one with slack.
example : Nat.fib 18 = 2 ^ 3 * 17 * 19 ∧ abcRadical (Nat.fib 18) = 2 * 17 * 19 ∧
    simplePart (Nat.fib 18) = 17 * 19 := by decide +kernel

example : Nat.fib 18 * simplePart (Nat.fib 18) = 2 * abcRadical (Nat.fib 18) ^ 2 := by
  decide +kernel

-- 144 = 2⁴ · 3² has no simple prime.
example : Nat.fib 12 = 144 ∧ abcRadical 144 = 6 ∧ simplePart 144 = 1 := by decide +kernel

-- The exponent 1/2 is not enough. Squares of primes tend to infinity and satisfy
-- the radical bound with c = 1, but no prime divides any of them exactly once.
noncomputable def primeSquare (n : ℕ) : ℕ := Nat.nth Nat.Prime n ^ 2

theorem half_fails : (∀ n, primeSquare n ≠ 0) ∧ Tendsto primeSquare atTop atTop ∧
    (∀ n, (1 : ℝ) * (primeSquare n : ℝ) ^ (1 / 2 : ℝ) ≤ abcRadical (primeSquare n)) ∧
    simplePrimes primeSquare = ∅ := by
  have prime (n : ℕ) : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  refine ⟨fun n => pow_ne_zero 2 (prime n).ne_zero, ?_, fun n => ?_, ?_⟩
  · exact (tendsto_pow_atTop two_ne_zero).comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  · rw [primeSquare, abcRadical, Nat.primeFactors_prime_pow two_ne_zero (prime n),
      Finset.prod_singleton, one_mul, ← Real.sqrt_eq_rpow, Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)]
  · refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨hp, n, div, once⟩
    have same := (Nat.prime_dvd_prime_iff_eq hp (prime n)).1 (hp.dvd_of_dvd_pow div)
    exact once (by rw [primeSquare, same])

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``radical_sq_le, ``simplePart_lower, ``infinite_simplePrimes, ``fibonacci,
      ``fibonacci_simplePart, ``half_fails, ``simple_primes_of_radical_lower] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``simplePart_lower, [``radical_sq_le]),
      (``infinite_simplePrimes, [``simplePart_lower]),
      (``fibonacci, [``infinite_simplePrimes]),
      (``fibonacci_simplePart, [``simplePart_lower])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    if deps.contains ``simple_primes_of_radical_lower then
      throwError "{name} uses the original conclusion"
