/- Reading edition
States that root height bounds are attained up to constants and that, for odd degree d ≥
3, monic root separation and rational approximation bounds are sharp along polynomials of
arbitrarily large discriminant.
-/

import P.GeometricBounds.R.RootDifferenceHeightStatements

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2

def RootsHeightSharp : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ℚ[X])
  (α : Fin d → E), Function.Injective α ∧ f.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) ∧ {w | ¬ HasGoodReductionAt4 f w}.Finite ∧
    M ≤ diffHeight2 α / finrank ℚ E ∧ primeSum2 {w | ¬ HasGoodReductionAt4 f w} ≤ diffHeight2 α / finrank ℚ E + B

def RootsHeightSharpOverField : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (F E : Type) (_ : Field F) (_ : NumberField F)
  (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (f : F[X]) (α : Fin d → E), finrank ℚ F ≤ d ∧
    Function.Injective α ∧ f.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧ {w | ¬ HasGoodReductionAt4 f w}.Finite ∧
    M ≤ diffHeight2 α / finrank F E ∧ primeSum2 {w | ¬ HasGoodReductionAt4 f w} ≤ B ∧
    Real.log |(NumberField.discr F : ℝ)| ≤ diffHeight2 α / finrank F E + B

def MonicSeparationSharp : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
  M ≤ |(f.discr : ℝ)| ∧ ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, |(f.discr : ℝ)| ≤ B * ‖α - β‖

def ApproximationSharp : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.natDegree = d ∧ M ≤ |(f.discr : ℝ)| ∧
  ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ∃ q : ℚ, aeval q f ≠ 0 ∧ ‖α - q‖ ≤ ‖α - β‖ ∧
    size f * q.den ≤ B * |(f.discr : ℝ)| ∧ ‖α - q‖ * (|(f.discr : ℝ)| * (q.den : ℝ) ^ 2) ≤ B

end ArithmeticCore.MilnorWood2
