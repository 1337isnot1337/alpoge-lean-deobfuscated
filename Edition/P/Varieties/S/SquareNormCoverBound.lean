/- Reading edition
Derives from the core manifold axioms that the normalized squared norm of a top form is
continuous and its integral is bounded by the sum of coordinate integrals over a
measurable cover.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.C.CanonicalVolumeDensity
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel

theorem square_norm_integral_cover_bound : ChartAnalysisLaws → SquareNormIntegralCoverBound := fun C _ _ _ _ _ _ _ K _ h => ⟨CanonicalVolumeDensity.continuous_density_ratio C h, CanonicalVolumeDensity.all C K.exists_measure_of_chart_densities h⟩

end ProjectiveVarieties2.OperatorModel
