/- Reading edition
Defines rigidity of integer sequences with constant second difference of squares, and the
resulting Diophantine definability of squaring and multiplication, with implications
between these statements.
-/

module
public import P.Consequences.S.SquareSequenceDefinabilityOfArithmetic

@[expose] public section

namespace ArithmeticResults

def SquareSequenceRigid (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i : ℕ, i < M → x i ^ 2 = ((i : ℤ) + c) ^ 2

def SquareDefinable (M₀ : ℕ) : Prop :=
  ∀ M : ℕ, M₀ ≤ M → ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, isSquareProgression M x u ∧ u 0 = y

def ProductDefinable (M : ℕ) : Prop :=
  ∀ x y z : ℤ, x * y = z ↔ ∃ u v w : ℕ → ℤ, isSquareProgression M (x + y) u ∧
    isSquareProgression M x v ∧ isSquareProgression M y w ∧ u 0 = v 0 + w 0 + 2 * z

def RigidImpliesSquareDefinable : Prop :=
  ∀ M₁ : ℕ, SquareSequenceRigid M₁ → SquareDefinable (max M₁ 2)

def RigidImpliesProductDefinable : Prop :=
  ∀ M₁ : ℕ, SquareSequenceRigid M₁ → ProductDefinable (max M₁ 2)

def SquareImpliesProductDefinable : Prop :=
  ∀ M₀ : ℕ, SquareDefinable M₀ → ProductDefinable M₀

end ArithmeticResults
