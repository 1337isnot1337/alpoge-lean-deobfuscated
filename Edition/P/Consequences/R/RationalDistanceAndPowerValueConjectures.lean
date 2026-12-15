/- Reading edition
Defines rational distance planar sets and several Diophantine rigidity statements about
squares, powerful values and perfect power values, together with implications from uniform
counting bounds to these statements.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Module Polynomial

def IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

def AllQuadraticFieldsSatisfy : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → FieldGapPrincipleAll F

def SquaresSecondDifferenceRigidity : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def NoLongPowerfulValueRuns : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → IsPowerful (f.eval (i : ℤ))

def PerfectPowerValuesRigidity : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def RationalDistanceSetsAlgebraic : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ p ∈ S, MvPolynomial.eval (fun i => p i) P = 0

def RationalDistanceSetsNotDense : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → ¬ Dense S

def UniformBoundImpliesSquaresRigidity : Prop := UniformSeparablePolynomialHeightBound → SquaresSecondDifferenceRigidity

def UniformBoundImpliesPowerfulRuns : Prop := UniformSeparablePolynomialHeightBound → NoLongPowerfulValueRuns

def UniformBoundImpliesPerfectPowers : Prop := UniformSeparablePolynomialHeightBound → PerfectPowerValuesRigidity

def QuadraticImpliesRationalDistAlgebraic : Prop := AllQuadraticFieldsSatisfy → RationalDistanceSetsAlgebraic

def LinearBoundImpliesRationalDistAlgebraic : Prop := SeparableGapPrincipleUniform → RationalDistanceSetsAlgebraic

def LinearBoundImpliesRationalDistNotDense : Prop := SeparableGapPrincipleUniform → RationalDistanceSetsNotDense

end ArithmeticResults
