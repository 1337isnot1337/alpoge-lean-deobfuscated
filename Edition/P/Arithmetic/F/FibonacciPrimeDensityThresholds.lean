/- Reading edition
Defines explicit thresholds and implications connecting Fibonacci quotient bounds, density
of indices with simple primitive prime divisors and logarithmic counts of qualifying
primes.
-/

module
public import P.Arithmetic.F.FibonacciPrimitivePrimeCountingFramework
public import P.Arithmetic.I.IndexedArithmeticInequalityFamilies

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

def fibQuotientConstant (k : ℕ) : ℕ := (3600 * k) ^ 2

def fibIndexDensityThreshold (C : ℕ) : ℕ := 27 * (48 * C + 101)

def fibPrimeCountThreshold (k : ℕ) : ℕ := 2 ^ (fibIndexDensityThreshold (fibQuotientConstant k) + 2)

def fibSimplePartQuotientBound (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / simplePrimePart (Nat.fib n) : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)

def fibPrimitiveIndexDensity (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ≤ 5 * ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsSimplePrimitiveFibDivisor p n}.ncard : ℝ)

def fibPrimeLogCountBound (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p)}.ncard : ℝ)

def fibQuotientBoundFromInequality : Prop :=
  KFullRadicalPowerBound → ∀ k : ℕ, FibonacciRadicalInequalityAt (1 / 64) k → fibSimplePartQuotientBound (fibQuotientConstant k)

def fibIndexDensityFromQuotient : Prop :=
  ∀ C : ℕ, fibSimplePartQuotientBound C → FibSimplePartBoundWithoutPrimitive → ReciprocalPrimeFactorLevelBound → FibGoldenRatioBounds →
    fibPrimitiveIndexDensity (fibIndexDensityThreshold C)

def FibPrimeCountFromIndexDensity : Prop :=
  ∀ N₀ : ℕ, fibPrimitiveIndexDensity N₀ →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsSimplePrimitiveFibDivisor p n → ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p)) →
      FibGoldenRatioBounds → fibPrimeLogCountBound 10 (2 ^ (N₀ + 2))

def fibPrimeThresholdComputable : Prop := Computable fibPrimeCountThreshold

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
