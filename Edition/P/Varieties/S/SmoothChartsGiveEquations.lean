/- Reading edition
Shows that smooth charts at a point yield local defining equations, obtained from a
tangent dimension computation producing a degree, a codimension and a generating
polynomial family.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.T.TangentDimensionAndTranscendenceBases

set_option autoImplicit false

namespace ProjectiveVarieties2

theorem smooth_charts_give_equations : DirectionsIncluded → SmoothChartsGiveEquations := fun o _ _ E _ _ _ _ _ z hn hz => by
  obtain ⟨d, q, G, hG, hS⟩ := TangentDimension.forms2 (E := E) z 0 (hz 0).1
  exact ⟨d, q, G, TangentDimension.weightedColumnBlocks o.sat o.gen o.saturation6 o.latticeInput o.derive z hn hz G hG hS,
    fun h => (hz 0).1 (congrFun h 0), hS⟩

end ProjectiveVarieties2
