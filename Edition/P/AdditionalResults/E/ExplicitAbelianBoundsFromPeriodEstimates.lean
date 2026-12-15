/- Reading edition
Combines the integral and Thue corollaries obtained from concrete period lattice estimates
with the general implication yielding explicit abelian height bounds.
-/

import P.Periods.S.ScaledLevelEstimatesAssembly
import P.AdditionalResults.A.AckermannBoundsForAbelianVarieties

namespace NumberFieldHeights4

theorem explicit_abelian_height_bounds : ExplicitAbelianHeightBounds := abelian_bounds_of_integral_and_thue PeriodLatticeRealization.ConcreteEstimates.integral_thue_of_pipeline

end NumberFieldHeights4
