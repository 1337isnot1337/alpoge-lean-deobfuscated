/- Reading edition
Re-exports a smooth hypersurface result and an imported logarithmic hyperbolic bound under
a common namespace, whose precise content depends on externally defined predicates.
-/

import P.Hypersurfaces.M.MetricAndHyperbolicityAssembly

namespace QuantitativeHeightResults
theorem smooth_hypersurfaces_result : SmoothHypersurfaces2.ExistsInvariantFormMetric := SmoothHypersurfaces2.smooth_hypersurfaces_result
theorem hyperbolic : SmoothHypersurfaces2.Hyperbolic2 := SmoothHypersurfaces2.hyperbolic
end QuantitativeHeightResults
