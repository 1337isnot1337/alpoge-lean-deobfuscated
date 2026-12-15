import Notes.FibonacciRadical.SimplePrimes
import P.Consequences.A.AbcCorollariesAndEffectiveBounds
import P.Consequences.L.LargeSimpleFibonacciPrimeDivisors
import Lean

open ArithmeticResults ArithmeticResults.EffectiveArithmeticCorollaries StatementData
open AbcInequalityRationals.AbcStatement FibonacciRadical

/-! ## The same abc, the same conclusions -/

-- The source module and the published statement use the same radical and the same inequality.
example : @naturalRadical = @abcRadical := rfl
example : @NaturalInequalityAt = @AbcInequalityAt := rfl

-- The two qualitative consequences in project 05, with the same hypothesis.
example : (type_of% @radical_lower) = AbcImpliesFibonacciRadicalBound := rfl
example : (type_of% @radical_lower) = (type_of% @abc_implies_fibonacci_radical_bound) := rfl

theorem source_infinite : AbcImpliesInfiniteSimpleFibPrimes := fun abc =>
  let ⟨_, hK⟩ := abc (1 / 4) (by norm_num)
  infinite_simple_primes (by norm_num) (by norm_num) hK

-- The source writes the Lucas number as 2F(n+1) - F(n).
example : FibonacciLucasSquareIdentity := fun n => by
  have line : (lucas n : ℤ) = 2 * Nat.fib (n + 1) - Nat.fib n := by
    have := lucas_add_fib n
    omega
  rw [← line]
  exact lucas_sq n

-- The source inequality has F² in place of 5F².
theorem source_inequality {ε K : ℝ} (hε : 0 < ε) (abc : AbcInequalityAt ε K) :
    FibonacciRadicalInequalityAt ε K := fun n hn =>
  (by nlinarith [sq_nonneg (Nat.fib n : ℝ)] : (Nat.fib n : ℝ) ^ 2 ≤ 5 * (Nat.fib n : ℝ) ^ 2).trans
    (fib_sq_le hε abc hn)

-- The source predicate for explicit bounds, whose slope is 10 instead of 8.
example {k : ℕ} (abc : AbcInequalityAt (1 / 7) (2 ^ k)) : FibonacciSimplePrimeBound (42 + 8 * k) :=
  fun _ _ hn => simple_prime_above abc (by omega)

/-! ## The published statement -/

-- The only hypothesis left is the public proposition itself.
example (abc : AbcInequalityRationals.Statement) (y n : ℕ)
    (hn : 42 + 8 * 2 ^ 2 ^ 162 + 8 * y ≤ n) :
    ∃ p, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n :=
  explicit_simple_prime abc <|
    (congrArg (fun t => 42 + 8 * t + 8 * y) (tower_two 162)).trans_le hn

example (abc : AbcInequalityRationals.Statement) :
    {p : ℕ | p.Prime ∧ ∃ n, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite :=
  infinite_simple_primes (by norm_num) (by norm_num) (abc 3)

/-! ## The examples in the guide -/

example : Nat.fib 12 = 144 ∧ lucas 12 = 322 ∧ 5 * 144 ^ 2 + 4 = 322 ^ 2 ∧
    Nat.gcd (5 * 144 ^ 2) 4 = 4 ∧ 5 * 72 ^ 2 + 1 = 161 ^ 2 ∧ 5 * 72 ^ 2 = 25920 ∧
    naturalRadical (25920 * 1 * 25921) = 4830 ∧ naturalRadical 144 = 6 := by
  decide +kernel

example : Nat.fib 5 = 5 ∧ lucas 5 = 11 ∧ 11 ^ 2 + 4 = 5 * 5 ^ 2 ∧ Nat.gcd (11 ^ 2) 4 = 1 ∧
    naturalRadical (121 * 4 * 125) = 110 := by decide +kernel

-- The square of a prime has radical exactly its square root and no simple prime.
example {q : ℕ} (hq : q.Prime) : naturalRadical (q ^ 2) ^ 2 = q ^ 2 ∧
    ¬ HasSimplePrimeAbove 0 (q ^ 2) := by
  refine ⟨by rw [naturalRadical, Nat.primeFactors_prime_pow two_ne_zero hq,
    Finset.prod_singleton], ?_⟩
  rintro ⟨p, hp, -, div, once⟩
  rw [(Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow div)] at once
  exact once dvd_rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``abc_with_common_factor, ``lucas_sq, ``common_factor, ``fib_sq_le,
      ``radical_bound, ``radical_lower, ``explicit_radical_bound, ``radical_sq_dvd,
      ``simple_prime_of_radical, ``eventually_simple_prime, ``infinite_simple_primes,
      ``simple_prime_above, ``explicit_simple_prime, ``source_infinite, ``source_inequality,
      ``abc_implies_fibonacci_radical_bound, ``abc_implies_inf_simple_fib_primes,
      ``fibonacci_simple_prime_reduction] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  -- The new proofs use their own steps.
  for (name, steps) in [
      (``fib_sq_le, [``abc_with_common_factor, ``lucas_sum]),
      (``radical_bound, [``fib_sq_le]),
      (``radical_lower, [``radical_bound]),
      (``explicit_radical_bound, [``radical_bound]),
      (``simple_prime_of_radical, [``radical_sq_dvd]),
      (``eventually_simple_prime, [``radical_bound, ``simple_prime_of_radical]),
      (``simple_prime_above, [``radical_bound, ``simple_prime_of_radical]),
      (``explicit_simple_prime, [``simple_prime_above])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
  -- The proof files do not import any module of the proof library.
  let env ← getEnv
  for file in [`Notes.FibonacciRadical.RadicalBound, `Notes.FibonacciRadical.SimplePrimes] do
    let some i := env.getModuleIdx? file | throwError "{file} is not loaded"
    for used in env.header.moduleData[i.toNat]!.imports do
      if (`P).isPrefixOf used.module then throwError "{file} imports {used.module}"
