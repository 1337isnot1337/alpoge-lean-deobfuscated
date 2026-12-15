/- Reading edition
Defines regular m-fold differentials in Laurent series algebras, local valuation and
archimedean mass conditions, and states a uniform bound on the height of their constant
coefficients after base change.
-/

import P.GeometricBounds.C.CurveAlgebraReductionHeight

noncomputable section

open NumberField Module MeasureTheory
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2

variable {F : Type} [Field F]

def IsPluriform2 (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧
  η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def IsIntegralForm2 (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (v : AbsoluteValue F ℝ) : Prop :=
  ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) → ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
    O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m

def HasUnitMass2 (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (σ : F →+* ℂ) : Prop := ∃ φ a b : A, b ≠ 0 ∧
  b.1 * η = a.1 * LaurentSeries.derivative F φ.1 ^ m ∧
    ∫⁻ T : ℂ, ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ ∧ x φ = T}, ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1

def FormsLe2 [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPluriform2 m A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 m A (η v) σ) →
    (∀ v, IsPluriform2 m A (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ IsIntegralForm2 m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def extend2 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : Subalgebra E E⸨X⸩ :=
  Algebra.adjoin E ((fun y : F⸨X⸩ => y.map (algebraMap F E)) '' A)

def UniformDifferentialHeightBound (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve2 g A →
  (∀ w ∉ S, HasSmoothIntegralModel g A w.1) → ∀ m : ℕ, 0 < m → FormsLe2 m (extend2 A E) (m * finrank F E *
    ((1 + ε) * (primeSum2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end ArithmeticCore.MilnorWood2
