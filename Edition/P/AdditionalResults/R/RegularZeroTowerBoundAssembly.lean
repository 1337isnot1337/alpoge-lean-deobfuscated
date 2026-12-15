/- Reading edition
Combines four regular zero estimates to derive the stated tower bound at E(1,b) under the
prescribed lower bound on b.
-/

import P.AdditionalResults.E.ExplicitTowerBoundsSummary
import P.AdditionalResults.T.ThetaGraphParametrizationConstruction

set_option autoImplicit false

theorem GrowthBounds.tower_bound_of_regular_zero_estimates : GrowthBounds.ThreeCirclesBound :=
  GrowthBounds.graph_parametrization_of_zero_bounds GrowthBounds.RegularZeroBounds.all.1 GrowthBounds.RegularZeroBounds.all.2.1 GrowthBounds.RegularZeroBounds.all.2.2.1 GrowthBounds.RegularZeroBounds.all.2.2.2.1 GrowthBounds.RegularZeroBounds.all.2.2.2.2
