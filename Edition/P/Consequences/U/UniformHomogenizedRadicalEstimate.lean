/- Reading edition
Defines a radical inequality for separable integer polynomials evaluated homogeneously at
coprime pairs, with coefficient dependence controlled by a degree-dependent exponent
function.
-/

module
public import P.Consequences.R.RadicalBoundsAndDiophantineConsequences
public import P.Consequences.U.UniformPolynomialRadicalPredicates
public import P.Consequences.S.SzpiroHallHeightConjectureForms

@[expose] public section

namespace ArithmeticResults

open Real Polynomial StatementData NumberField

def UniformBinaryFormRadicalBound (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, 2 ≤ H → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * homogenizedEval2 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ M f.natDegree n * (abcRadical (b * homogenizedEval2 f a b).natAbs : ℝ)

end ArithmeticResults
