/- Reading edition
Formulates reductions from uniform bounds on rational square values of split quintics to
bounds for square sums, shifted products, subset sums and common factor gaps.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticResults.DiscriminantIdealSquareCriterion

def SplitQuinticSquareValueBound : Prop :=
  ∃ B : ℕ, ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
    {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def ShiftedProductSquareSetBound : Prop :=
  ∃ B : ℕ, ∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ B

def BipartiteSquareSumBound : Prop :=
  ∃ B : ℕ, ∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) →
    A'.encard ≤ B

def PairwiseSquareSumBound : Prop :=
  ∃ B : ℕ, ∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ B

def InjectiveSquareCubeDimensionBound : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D →
    Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
      ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def FiveIntegerCommonFactorGapBound : Prop :=
  ∃ B : ℕ, ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) →
    {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def QuinticToShiftedProductBound : Prop := SplitQuinticSquareValueBound → ShiftedProductSquareSetBound

def QuinticToBipartiteSquareSum : Prop := SplitQuinticSquareValueBound → BipartiteSquareSumBound

def QuinticToPairwiseSquareSum : Prop := SplitQuinticSquareValueBound → PairwiseSquareSumBound

def QuinticToInjectiveSquareCube : Prop := SplitQuinticSquareValueBound → InjectiveSquareCubeDimensionBound

def QuinticToCommonFactorGaps : Prop := SplitQuinticSquareValueBound → FiveIntegerCommonFactorGapBound

def BipartiteToPairwiseSquareSum : Prop := BipartiteSquareSumBound → PairwiseSquareSumBound

def BipartiteToInjectiveSquareCube : Prop := BipartiteSquareSumBound → InjectiveSquareCubeDimensionBound

end ArithmeticResults.DiscriminantIdealSquareCriterion
