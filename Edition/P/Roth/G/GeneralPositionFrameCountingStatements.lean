/- Reading edition
Defines nonnegativity and nonvanishing conditions, a frame selection inequality involving
truncated counting and proximity sums, and a combined bound constant. The quantity
`hhNonneg2` in the inequality is a complexity term, equal to one plus the logarithm of
the absolute discriminant for coordinate-sum forms. It is not a nonnegativity statement.
-/

import P.Roth.Z.ZeroSumFrameAndHeightSpecifications

section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def TruncatedCountingSumNonneg : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ truncatedCountingSum L x

def GeneralPositionFormsNonzero : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → FormsInGeneralPosition L →
    ∀ j, L j ≠ 0

def GeneralPositionFrameInequality (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → FormsInGeneralPosition L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (infiniteIndex : InfinitePlace K → Fin n → Fin q) (finiteIndex : FinitePlace K → Fin n → Fin q),
      PlacewiseLinearIndependent L T infiniteIndex finiteIndex ∧
      (q : ℝ) * absoluteLogProjectiveHeight x ≤ frameProximitySum L T infiniteIndex finiteIndex x + truncatedCountingSum L x -
        (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ)) + C n q * hhNonneg2 L

def truncatedCountingBoundConstant (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end ArithmeticCore.Roth2.Subspace2
