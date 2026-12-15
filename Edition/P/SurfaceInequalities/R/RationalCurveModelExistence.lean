/- Reading edition
Defines the existence of a smooth curve over ℚ of genus at least two admitting a scheme
model satisfying the specified compatibility condition.
-/

import P.SurfaceInequalities.P.PluricanonicalModelsAndNodes

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open AlgebraicGeometry NumberField

def GlobalModel2 : Prop := ∃ (C : SmoothCurveData ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus2 ∧ IsStable2 C f i

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
