/- Reading edition
Extracts the stable multiplier degree bound and the relative Faltings height bound from
the established explicit abelian height estimates.
-/

import P.AdditionalResults.E.ExplicitTopFormAndFaltingsHeightBounds
import P.AdditionalResults.E.ExplicitAbelianBoundsFromPeriodEstimates

namespace NumberFieldHeights4

theorem stable_multiplier_degree_bound : StableMultiplierDegreeBound := explicit_abelian_height_bounds.bounded_images_form_sublattice.1

theorem relative_faltings_height_bound : RelativeFaltingsHeightBound := explicit_abelian_height_bounds.bounded_images_form_sublattice.2

end NumberFieldHeights4
