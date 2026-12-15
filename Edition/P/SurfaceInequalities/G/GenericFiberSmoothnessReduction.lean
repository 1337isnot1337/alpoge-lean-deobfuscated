/- Reading edition
Defines the hypothesis that stalks over the generic point of the base are formally smooth,
and reduces the chart smoothness locus statement to this generic case together with
integral model inputs.
-/

import P.SurfaceInequalities.S.SmoothLocusOfIntegralChart
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
open CategoryTheory AlgebraicGeometry SmoothCurveData

def GenericFibreFormallySmooth : Prop := ForIntegralModels fun {E A} _ _ _ _ C _ {𝒳} f i =>
  ∀ y, (f y).asIdeal = ⊥ → (f.stalkMap y).hom.FormallySmooth

theorem reduce (point_bound_inputs : CurveFoundationInputs) (hint : Integral) (hgen : GenericFibreFormallySmooth) : SmoothLocusOfCharts := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm U δ hc y hy
  obtain ⟨hI, e, -, he, -, -, -⟩ := hint E A C 𝒳 f i hm
  have key := chart2 point_bound_inputs C f e he U δ hc y hy
  exact ⟨key, fun h0 => key.mp (hgen E A C 𝒳 f i hm y h0)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.generic_reduction_proof
