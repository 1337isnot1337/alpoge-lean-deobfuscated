/- Reading edition
Derives the domain and chart bounds, the cube input size statement, and the optimal loci
bound as the three components obtained from the preliminary height hypotheses.
-/

import Mathlib
import P.AdditionalResults.P.PreliminaryHypothesesAssembly
import P.AdditionalResults.T.ThetaComparisonAuxiliaryCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.AlgIndependence

theorem preliminary_hypotheses : PreliminaryHeightHypotheses := preliminary_hypotheses_of_comparison C.boundedThetaComparison_of_inputs
theorem domain_and_chart_bounds_hold : EffectiveDomainAndChartBounds := (bounds_of_preliminary_hypotheses preliminary_hypotheses).1
theorem cube_input_size_holds : auxiliaryStatement2 := (bounds_of_preliminary_hypotheses preliminary_hypotheses).2.1
theorem optimal_loci_bound_holds : effectiveOptimalLociBound := (bounds_of_preliminary_hypotheses preliminary_hypotheses).2.2

end EffectiveModularRelations.AlgIndependence
