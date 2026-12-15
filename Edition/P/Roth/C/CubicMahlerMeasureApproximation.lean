/- Reading edition
States Mahler-measure bounds for approximating real roots of absolute value at most one
of integer cubics without rational roots. The two forms use an existential threshold
and a supplied threshold function.
-/

import P.Roth.W.WeightedHomogeneousValueBounds

section

noncomputable section
namespace ArithmeticCore.WeightedFormValues

def binaryCubicComplexPoly (c : Fin 4 → ℤ) : Polynomial ℂ :=
  Polynomial.C (c 0 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (c 1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (c 2 : ℂ) * Polynomial.X + Polynomial.C (c 3 : ℂ)

def CubicRootApproximationMahlerBound (β H0 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → evalBinaryCubic c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y →
    15 * (binaryCubicComplexPoly c).mahlerMeasure * max 1 H0 ≤ y →
      ((binaryCubicComplexPoly c).mahlerMeasure * y) ^ (-cubicApproximationExponent β) / 150 < |α - x / y|

def EffectiveCubicRootApproximationMahler : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ H0 : ℝ, CubicRootApproximationMahlerBound β H0

def CubicRootApproximationMahlerWithThresholds (H0 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → CubicRootApproximationMahlerBound (1 / ((n : ℝ) + 1)) (H0 n)

end ArithmeticCore.WeightedFormValues
