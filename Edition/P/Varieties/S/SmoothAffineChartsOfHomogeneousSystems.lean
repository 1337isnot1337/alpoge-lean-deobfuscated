/- Reading edition
Shows that affine charts of a nondegenerate system of homogeneous polynomials of equal
degree are smooth algebras at points whose chosen coordinate is nonzero, by invoking a
chart smoothness lemma.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.S.SmoothnessOfAffineCharts
set_option autoImplicit false

namespace ProjectiveVarieties2
theorem affine_chart_smooth : DirectionsIncluded → AffineChartSmooth := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG hCond g hGMem => AffineChartSmoothness.chart2 hCond hG hGMem g.2
end ProjectiveVarieties2
