/- Reading edition
Defines thresholds for large prime factors of shifted factorials and powers, together with
bounds on factorial representations by products of closely spaced integers.
-/

module
public import P.Arithmetic.I.IndexedArithmeticInequalityFamilies
public import P.Arithmetic.S.ShiftedFactorialAndPowerPrimeBounds
public import P.Arithmetic.F.FactorialFactorSetDiameter

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

open scoped Nat

def shiftedFactorialPrimeThreshold (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def shiftedPowerPrimeThreshold (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def shiftErrorFactor (m k : ℕ) : ℕ := (1 + k * m) ^ k

def factorialExpFactor (m k K₀ : ℕ) : ℕ :=
  (1 + shiftErrorFactor m k) *
    ((K₀ + 1) ^ k * (shiftErrorFactor m k * k ^ k) ^ (k + 1)) ^ k

def factorialPowerBase (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def factorialProductBound2 (m k K₀ : ℕ) : ℕ :=
  4 * factorialExpFactor m k K₀ * factorialPowerBase k ^ 2 + 2 * k ^ k

def factorialSpacingThreshold (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), factorialProductBound2 m k (K (k - 1))

def shiftedFactorialPrimeBound (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (largestPrimeFactor ((n ! : ℤ) + b).natAbs : ℝ)

def shiftedPowerPrimeBound (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * largestPrimeFactor ((a : ℤ) ^ n + b).natAbs

def factorialFactorSpacing (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def boundedShiftFactorialIndexBound (K : ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ D : Finset ℕ, D ⊆ Finset.range (m + 1) → D.card = k →
    ∀ x n : ℕ, 1 ≤ x → ∏ d ∈ D, (x + d) = n ! → n ≤ factorialProductBound2 m k (K (k - 1))

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
