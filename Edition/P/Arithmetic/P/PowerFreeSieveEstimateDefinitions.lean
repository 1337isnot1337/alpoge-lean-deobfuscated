/- Reading edition
States the resultant, modular root count, distinct prime factor, polynomial value divisor
and series tail estimates supporting the explicit power-free sieve error bound.
-/

module
public import P.Arithmetic.E.ExplicitPowerFreeSieveConstants
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements
public import P.Arithmetic.P.PolynomialCountingAndSieveBounds

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

def NonzeroDerivativeResultantBezout : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 ∧
      ∃ u w : ℤ[X], u * f + w * derivative f = C (f.resultant (derivative f) f.natDegree (f.natDegree - 1))

def ResultantAbsBound : Prop :=
  ∀ (f g : ℤ[X]) (m n B : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → (∀ i, |f.coeff i| ≤ (B : ℤ)) →
    (∀ i, |g.coeff i| ≤ (B : ℤ)) → |f.resultant g m n| ≤ (((m + n).factorial * B ^ (m + n) : ℕ) : ℤ)

def BoundedDerivativeBezout2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (factorialPowerBound2 f.natDegree H : ℤ) ∧ u * f + w * derivative f = C D

def SquarefreeModulusRootCountBound : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      rootCountMod2 f (d ^ k) ≤ rootCountFactor f.natDegree H k * f.natDegree ^ d.primeFactors.card

def OmegaPowerBound : Prop :=
  ∀ r M n : ℕ, 1 ≤ M → 1 ≤ n →
    (r : ℝ) ^ n.primeFactors.card ≤ (iteratedPowerBound r M : ℝ) * (n : ℝ) ^ (1 / (M : ℝ))

def NegativePowerSumBound : Prop :=
  ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 1 + 1 / (M : ℝ) ≤ s → ∀ Y Z : ℕ, 1 ≤ Y →
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (M : ℝ) * (Y : ℝ) ^ (1 - s)

def TruncatedDensityBound : Prop :=
  ∀ (f : ℤ[X]) (k K M : ℕ), 2 ≤ k → 2 ≤ M →
    (∀ d : ℕ, Squarefree d → (rootCountMod2 f (d ^ k) : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ (1 / (M : ℝ))) →
      ∀ Y : ℕ, 1 ≤ Y →
        |powerFreeDensitySeries f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k| ≤
          2 * (K : ℝ) * (Y : ℝ) ^ (1 + 1 / (M : ℝ) - k)

def RootCountHundredthPowerBound : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      (rootCountMod2 f (d ^ k) : ℝ) ≤ ((rootCountFactor f.natDegree H k * iteratedPowerBound f.natDegree 100 : ℕ) : ℝ) *
        (d : ℝ) ^ (1 / (100 : ℝ))

def PolynomialValueDivisorBound : Prop :=
  ∀ (f : ℤ[X]) (H N : ℕ), 1 ≤ f.natDegree → 1 ≤ N → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m X : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
        (valueDivisorFactor f.natDegree H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ)))

def ExplicitPowerFreeSieveError : Prop := PowerFreeSieveErrorBound sieveErrorConstant

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
