/- Reading edition
Defines computable bounds for a genus-dependent inequality and for exceptional prime norms
and polynomial models of curves satisfying specified local conditions.
-/

import P.SurfaceInequalities.A.ArithmeticHeightBoundStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

open Module NumberField IsDedekindDomain SmoothCurveData

def ComputableBmyBound : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  BoundsWith2 g d ε (A (g, d, n))

def ComputableCurveModelBound : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F), 2 ≤ g → finrank ℚ F ≤ d → C.genus2 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, minNodeCount C l ≠ 0 → HasModelWithThickNodes C l m) → {l | minNodeCount C l ≠ 0}.Finite ∧
    ∑ᶠ (l) (_ : minNodeCount C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1) ∧
    ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), Irreducible G ∧ IsBoundedPlanePresentation (8 * g - 8) z G ∧
      coefficientHeightSum3 G ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
