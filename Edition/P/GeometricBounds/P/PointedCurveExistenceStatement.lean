/- Reading edition
States that over every number field and positive genus there exists a gapped curve algebra
with two distinct points and regular differentials satisfying archimedean and
nonarchimedean bounds with nonzero constants.
-/

import P.GeometricBounds.P.PointedDifferentialStatements

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2

def PointedCurveExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (A : Subalgebra F F⸨X⸩) (χ : Fin 2 → A →ₐ[F] F) (I : Ideal A), IsPointedCurve2 g A ∧ extend2 A F = A ∧
    Function.Injective χ ∧ (I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (A ⧸ I) = 2) ∧ ∀ m : ℕ, 0 < m → ∃ η θ : F⸨X⸩,
      (IsPluriform2 m A η ∧ IsPolarForm2 m χ η ∧ η.coeff 0 ≠ 0 ∧ ∀ σ, HasUnitMass2 m A η σ) ∧
      (IsPluriform2 m A θ ∧ IsPolarForm2 m χ θ ∧ θ.coeff 0 ≠ 0 ∧ ∀ v, IsIntegralForm2 m A θ v) ∧
      {v : FinitePlace F | v (θ.coeff 0) ≠ 1}.Finite

end ArithmeticCore.MilnorWood2
