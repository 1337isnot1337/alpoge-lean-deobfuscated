/- Reading edition
Defines statements that abc-type hypotheses yield radical lower bounds for n! + b and aⁿ +
b, an expansion bound for shifted products, and spread of factor sets whose product is a
factorial.
-/

module
public import P.Arithmetic.F.FactorialSpacingAndPrimeFactorBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

open scoped Nat

def FactorialShiftRadicalFromAbc : Prop :=
  RadicalFourPowLargestPrimeBound → LogFactorialLowerBound → ∀ K₀ : ℕ, ShiftedFactorialRadicalInequalityAt 1 K₀ →
    shiftedFactorialPrimeBound (shiftedFactorialPrimeThreshold K₀)

def PowerShiftRadicalFromAbc : Prop :=
  RadicalFourPowLargestPrimeBound → ∀ K₀ : ℕ, ShiftedPowerRadicalInequalityAt 1 K₀ →
    shiftedPowerPrimeBound (shiftedPowerPrimeThreshold K₀)

def ShiftedProductExpansionBound : Prop :=
  ∀ (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ),
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card

def HalfExponentPowerBound : Prop :=
  ∀ A B n : ℕ, 1 ≤ A → 1 ≤ B → 4 * A * B ^ 2 ≤ n → A * B ^ n < n !

def FactorialIndexBoundFromEstimates : Prop :=
  FactorialPowerIndexBound → ShiftedProductExpansionBound → HalfExponentPowerBound → ∀ K : ℕ → ℕ,
    (∀ k : ℕ, 2 ≤ k → ShiftedPowerFactorialBoundAt (1 / (((k - 1 : ℕ) : ℝ) + 1)) (K (k - 1))) →
      boundedShiftFactorialIndexBound K

def FactorialProductSpreadFromBound : Prop :=
  ∀ K : ℕ → ℕ, boundedShiftFactorialIndexBound K → factorialFactorSpacing (factorialSpacingThreshold K)

def PrimeFactorThresholdsPrimitiveRecursive : Prop :=
  Primrec₂ shiftedFactorialPrimeThreshold ∧
    Primrec (fun p : ℕ × ℕ × ℕ => shiftedPowerPrimeThreshold p.1 p.2.1 p.2.2)

def FactorialSpacingBoundsComputable : Prop :=
  Primrec (fun p : ℕ × ℕ × ℕ => factorialProductBound2 p.1 p.2.1 p.2.2) ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (factorialSpacingThreshold K)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
