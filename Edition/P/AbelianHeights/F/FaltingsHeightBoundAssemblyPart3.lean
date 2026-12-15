/- Reading edition
Combines a period lattice realization result with imported inputs to derive level
realizations, discriminant and conductor bounds for relative Faltings heights, and point
height bounds.
-/

import P.AbelianHeights.T.ThetaHeightDiscriminantBoundPart2
import P.AbelianHeights.C.ConditionalHeightAndConductorBoundsPart2
import P.AbelianHeights.T.ThetaEmbeddingBoundRoutesPart2
import P.Periods.T.ThetaRealizationResultsPart2

namespace ArithmeticCore.AbelianHeights2

theorem level_realization_exists : NormalizedRefAfterQuarticExtExists :=
  theta_embedding_bound_via_height PeriodLatticeRealization.combined_theta_realization_results.1 PeriodLatticeRealization.combined_theta_realization_results.2.1

theorem relHeight_le_discr_bound : formHeightDiscriminantBound :=
  combined_bounds_of_selection uniform_prime_selection level_realization_exists

theorem relHeight_le_discr_bound_alt : ThetaRealizationHeightBound :=
  derived_bound_of_selection uniform_prime_selection level_realization_exists

theorem relHeight_conductor_bound : relHeightConductorBound :=
  rel_height_conductor_bound uniform_prime_selection level_realization_exists

theorem point_log_height_bound : thetaModelHeightBound2 :=
  discriminant_bound_of_selection uniform_prime_selection

end ArithmeticCore.AbelianHeights2
