/- Reading edition
P.M46015 (project-08) · From function fields to smooth curves
Line numbers in this note refer to the archive.
The bounds of P.M33361 are proved for function fields: a field `K` with
`IsCurveFunctionField F K` has a genus `genus2 F K` and a set of points `points2 F K`
(valuation rings over `F` whose residues come from `F`). The statements of the uniform
Mordell results are about smooth curves `C : SmoothCurveData F`. This module moves
bounds from the first setting to the second, assuming `CurveFunctionFieldComparison`.

- `ManyPointsGiveBoundedModel G` (lines 7–9) is the curve form of
  `BoundedModelOfManyPoints G`. It states: if `2 ≤ g` and `G g < #C(F)`, then
  - there is a model `P : F[X][X]` with `importedIsModel P t y` in the function field of `C`
  - `P` has degree at most `G g`
  - `P` has height at most `G (g + [F : ℚ]) · (1 + log |disc F|)`
- `genus_and_point_count_of_field_comparison` (lines 11–14) unpacks the comparison
  for one curve. It gives:
  - the function field of `C` satisfies `IsCurveFunctionField` (`h`, called `hFunctionField` by the two callers)
  - the genera agree, because the two spaces of regular forms are equal (`hSubEq`)
  - the point counts agree, through the equivalence `e`
- `imported_uniform_points_of_count` (lines 16–19) and `many_points_model_of_input`
  (lines 21–24) rewrite the genus with `gen` and the count with `card`, then apply the
  function-field bound.
-/

import P.Arithmetic.E.ExplicitUniformCurveAndPointBounds
import P.Curves.C.CurveFunctionFieldDictionary

namespace ArithmeticCore.SmoothCurveData
open ArithmeticResults.Curves2 Module NumberField Polynomial

def ManyPointsGiveBoundedModel (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F), 2 ≤ C.genus2 →
  G C.genus2 < ENat.card C.RationalPoint2 → ∃ (P : F[X][X]) (t y : C.field), importedIsModel P t y ∧ ArithmeticResults.Curves2.DegreeLe2 P (G C.genus2) ∧
    height2 P ≤ G (C.genus2 + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem CurveFunctionFieldComparison.genus_and_point_count_of_field_comparison (w : CurveFunctionFieldComparison) {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) : IsCurveFunctionField F C.field ∧
    C.genus2 = ArithmeticResults.Curves2.genus2 F C.field ∧ ENat.card C.RationalPoint2 = (points2 F C.field).encard := by
  obtain ⟨h, hSubEq, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) hSubEq, ENat.card_congr e⟩

theorem imported_uniform_points_of_count (w : CurveFunctionFieldComparison) {G : ℕ → ℕ} (h : UniformPointCountBound G) : RationalPointBoundByGenusAndDegree G := fun F _ _ C two => by
  obtain ⟨hFunctionField, gen, card⟩ := w.genus_and_point_count_of_field_comparison C
  rw [gen] at two ⊢
  exact card ▸ h F _ hFunctionField two

theorem many_points_model_of_input (w : CurveFunctionFieldComparison) {G : ℕ → ℕ} (h : BoundedModelOfManyPoints G) : ManyPointsGiveBoundedModel G := fun F _ _ C two many => by
  obtain ⟨hFunctionField, gen, card⟩ := w.genus_and_point_count_of_field_comparison C
  rw [gen] at two many ⊢
  exact h F _ hFunctionField two (card ▸ many)

end ArithmeticCore.SmoothCurveData
