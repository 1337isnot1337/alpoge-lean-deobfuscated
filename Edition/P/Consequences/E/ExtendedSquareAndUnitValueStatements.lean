/- Reading edition
Formulates bounds for square subset sums with nonzero increments and square runs of
nonsquare polynomials, together with an exceptional locus for all integral unit values.
-/

module
public import P.Consequences.S.SplitQuinticSquareSetReductions
public import P.Consequences.P.PolynomialSquareRunReductions
public import P.Consequences.E.ExceptionalLociForUnitsAndPowerfulValues

@[expose] public section

namespace ArithmeticResults.DiscriminantIdealSquareCriterion

open Polynomial StatementData

def SquareCubeDimensionBound : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D → (∀ i, a i ≠ 0) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def NonsquarePolynomialSquareRunBound : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def IntegralUnitLocusNonmultiple : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → HasOnlyTrivialSingularity F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, (MvPolynomial.eval x F = 1 ∨ MvPolynomial.eval x F = -1) →
        MvPolynomial.eval x G = 0

def QuinticToSquareCube : Prop := SplitQuinticSquareValueBound → SquareCubeDimensionBound

def EndpointExclusionToNonsquareRun : Prop := ArithmeticResults.UniformSeparablePolynomialHeightBound → NonsquarePolynomialSquareRunBound

def PairHeightToIntegralUnitLocus : Prop := PairHeightConjecture → IntegralUnitLocusNonmultiple

end ArithmeticResults.DiscriminantIdealSquareCriterion
