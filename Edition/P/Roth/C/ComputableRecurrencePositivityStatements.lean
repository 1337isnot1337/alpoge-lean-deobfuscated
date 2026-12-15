/- Reading edition
Defines uniform thresholds for eventual nonnegativity and finite tests for global
nonnegativity of simple integer recurrences, together with conditional computability
statements.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def PositivityThresholdWith2 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence2 k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith2 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence2 k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def RecurrenceThresholdReduction (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  InfinitePlaceExponentialSumBounds A → GeneratorDiscriminantBounds C →
    PositivityThresholdWith2 (zeroIndexBound A C) ∧ PositivityFiniteWith2 (totalZeroBound A C)

def ComputableNonnegativityBounds : Prop :=
  ComputableInfinitePlaceSumBounds → ∀ C : ℕ × ℕ → ℕ, Computable C → GeneratorDiscriminantBounds (fun n d => C (n, d)) →
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ PositivityThresholdWith2 N ∧
      PositivityFiniteWith2 N'

end ArithmeticCore.Roth2.Subspace2
