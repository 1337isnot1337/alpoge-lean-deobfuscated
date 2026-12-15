/- Reading edition
Defines radical bounds for homogenized polynomial values multiplied by their denominators
and specifies the uniform height exponent derived from a form height function.
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds
public import P.Arithmetic.I.IndexedArithmeticInequalityFamilies
public import P.Arithmetic.P.PolynomialRadicalBoundConstants

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

def HomogeneousRadicalWithDenominator (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * ArithmeticResults.homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ)

def UniformBinaryFormRadicalBound (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ q n : ℕ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = q → ∀ H : ℕ, 2 ≤ H →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * ArithmeticResults.homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ E q n * (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ)

def uniformRadicalExponent (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
