/- Reading edition
Defines sequences of squares with constant second difference 2. States that rigidity of
such sequences would let integer squaring and multiplication be expressed through the
existence of these sequences.
-/

module
public import P.Consequences.P.PolynomialValuesAndRationalDistanceReductions

@[expose] public section

namespace ArithmeticResults

def isSquareProgression (M : ℕ) (x : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ i < M, IsSquare (u i)) ∧ u 1 - u 0 = 2 * x + 1 ∧
    ∀ i : ℕ, i + 2 < M → u (i + 2) - 2 * u (i + 1) + u i = 2

def squaringViaSquareSequences : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, isSquareProgression M x u ∧ u 0 = y

def squareRigidityImpliesSquaring : Prop := SquaresSecondDifferenceRigidity → squaringViaSquareSequences

def multiplicationViaSquareSequences : Prop :=
  ∃ M : ℕ, ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, isSquareProgression M (x + y) u ∧
    isSquareProgression M x v ∧ isSquareProgression M y w ∧ u 0 = v 0 + w 0 + 2 * z

def squareRigidityImpliesMultiplication : Prop := SquaresSecondDifferenceRigidity → multiplicationViaSquareSequences

def squaringImpliesMultiplication : Prop := squaringViaSquareSequences → multiplicationViaSquareSequences

end ArithmeticResults
