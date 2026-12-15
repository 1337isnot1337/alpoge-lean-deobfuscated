/- Reading edition
Defines a height inequality for evaluated top forms outside a proper closed subset over
extensions of bounded degree and its reduction from a sharp pair bound.
-/

module
public import P.Vojta.S.SchemeChartsAndBadPlaces

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module

def SchemeTopFormHeightBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D →
  ∀ (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.IsSaturatedForm D a (ω i)) →
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
  ∀ P : V.RationalPoint2 F, P.pt ∉ Z → P.pt ∉ D.support →
  ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), SmoothProjModel.IsProjectiveReduction P V.coord y →
    SmoothProjModel.IsProjectiveReduction P ω z →
    Height.logHeight z / finrank k F ≤ V.truncatedCount2 D y +
      (Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|) +
      (a + ε) * (Height.logHeight y / finrank k F) + C

def SchemeHeightOfSharpPairBound : Prop := StatementData.SharpDiscriminantPairHeightBound → SchemeTopFormHeightBound

end ArithmeticCore.V.SchemeSetting2
