/- Reading edition
Defines primitive prime divisors of Fibonacci numbers occurring to exponent one and
formulates reductions from their index density to a logarithmic prime count.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

def IsSimplePrimitiveFibDivisor (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m

def FibNonWieferichPrimeLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤
      ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p)}.ncard : ℝ)

def FibonacciPrimeCongruence : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧ 2 * (Nat.fib (p + 1) : ZMod p) = 1 + 5 ^ (p / 2)

def FiveEulerCriterionModFive : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ((5 : ZMod p) ^ (p / 2) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4)

def PrimeDvdFibAdjustedIndex : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ Nat.fib (fibPrimeIndex p)

def FibCongruencesToAdjustedDivisibility : Prop := FibonacciPrimeCongruence → FiveEulerCriterionModFive → PrimeDvdFibAdjustedIndex

def FibMultipleIndexCongruence : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2]

def FibSimpleDivisorPersistence : Prop :=
  ∀ p n k : ℕ, p.Prime → p ∣ Nat.fib n → ¬ p ^ 2 ∣ Nat.fib n → ¬ p ∣ k → ¬ p ^ 2 ∣ Nat.fib (n * k)

def FibCongruenceToSimplePersistence : Prop := FibMultipleIndexCongruence → FibSimpleDivisorPersistence

def PrimitiveToAdjustedFibNondivisibility : Prop :=
  PrimeDvdFibAdjustedIndex → FibSimpleDivisorPersistence →
    ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsSimplePrimitiveFibDivisor p n → ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p)

def FibPowerfulPartBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / simplePrimePart (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ ε

def FibRadicalToPowerfulPartBound : Prop :=
  KFullRadicalPowerBound → (∀ ε : ℝ, 0 < ε → ∃ K, FibonacciRadicalInequalityAt ε K) → FibPowerfulPartBound

def FibSimplePartBoundWithoutPrimitive : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, ¬ IsSimplePrimitiveFibDivisor p n) →
    simplePrimePart (Nat.fib n) ≤ ∏ l ∈ n.primeFactors, Nat.fib (n / l)

def ReciprocalPrimeFactorLevelBound : Prop :=
  ∀ N : ℕ,
    ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}.ncard : ℝ) ≤
      16 / 21 * N

def FibGoldenRatioBounds : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n ≤ 3 * (Nat.fib n : ℝ) ∧
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n

def SimplePrimitiveFibIndexDensity : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ IsSimplePrimitiveFibDivisor p n}.ncard : ℝ)

def FibEstimatesToPrimitiveIndexDensity : Prop :=
  FibPowerfulPartBound → FibSimplePartBoundWithoutPrimitive → ReciprocalPrimeFactorLevelBound → FibGoldenRatioBounds →
    SimplePrimitiveFibIndexDensity

def PrimitiveDensityToFibPrimeCount : Prop :=
  SimplePrimitiveFibIndexDensity →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsSimplePrimitiveFibDivisor p n → ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p)) →
      FibGoldenRatioBounds → FibNonWieferichPrimeLowerBound

end ArithmeticCore.ExplicitTowerInstances
