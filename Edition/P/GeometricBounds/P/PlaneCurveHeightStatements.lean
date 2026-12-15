/- Reading edition
Defines smoothness of ternary forms and states height bounds for points on smooth plane
curves, including an explicit Ackermann-type constant, plus cofiniteness of good reduction
places for curve algebras.
-/

import P.GeometricBounds.C.CurveAlgebraReductionHeight

noncomputable section

open NumberField Height Module MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2

def DefinesSmoothPlaneCurve {R : Type} [CommRing R] (G : MvPolynomial (Fin 3) R) : Prop := ∀ (L : Type) [Field L] (ρ : R →+* L)
  (x : Fin 3 → L), G.eval₂ ρ x = 0 → (∀ i, (pderiv i G).eval₂ ρ x = 0) → x = 0

def PlaneCurveHeightBound (δ r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (G : MvPolynomial (Fin 3) F) (x : Fin 3 → F), G.IsHomogeneous δ → DefinesSmoothPlaneCurve G → eval x G = 0 →
    (δ - 3 : ℝ) * logHeight x ≤ (3 * (δ - 1) ^ 2 - 1 + ε) * logHeight (fun m : G.support => G.coeff m) +
      (1 + ε) * Real.log |(NumberField.discr F : ℝ)| + B

def HigherGenusPlanePointHeight : Prop := ∀ δ r : ℕ, 3 ≤ δ → ∀ ε > (0 : ℝ), ∃ B : ℝ, PlaneCurveHeightBound δ r ε B

def ExplicitPlaneCurveBound : Prop := ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → PlaneCurveHeightBound δ s (1 / (s + 1)) (ack 20 (s + 5))

def GoodReductionAlmostEverywhere : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → {w : FinitePlace F | ¬ HasSmoothIntegralModel g A w.1}.Finite

end ArithmeticCore.MilnorWood2
