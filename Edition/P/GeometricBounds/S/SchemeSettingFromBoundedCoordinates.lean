/- Reading edition
Combines bounded coordinate models, smoothness of standard filtration rings, and a finite
place criterion to establish the scheme setting for positive genus.
-/

import P.GeometricBounds.F.FunctionFieldReductionChain
import P.GeometricBounds.P.PlaneCurveHeightReductionInputs

namespace ArithmeticCore.MilnorWood2.Field

theorem scheme_setting_of_bounded_coordinates (m : GenusGapFiltrationRealization) (n : PlaneCurveHeights.SmoothnessOfNormalFiltration) (o : PlaneCurveHeights.GoodReductionOfNormalFiltration) : SchemeSetting2 := by
  intro F K _ _ _ _ g j pos hK ht
  obtain ⟨hM, ⟨C, hC, hd, e⟩, good⟩ := m F K g j pos hK ht
  refine ⟨⟨e ▸ n F g C pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit hC hd, hM⟩, fun w hw h => ?_⟩
  obtain ⟨O, D, μ, Φ, hO, hD, hd', hΦ, e'⟩ := good w h
  exact o F g _ w O D μ Φ pos hO hw hD hd' hΦ e'

end ArithmeticCore.MilnorWood2.Field
