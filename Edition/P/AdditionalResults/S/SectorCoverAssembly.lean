/- Reading edition
Combines the local and cusp sector-cover results with the j-fibre orbit property to obtain
both sector covers, then derives finiteness of the global sector cover of a variety.
-/

import Mathlib
import P.AdditionalResults.M.ModularTranslationAndOrbitCover
import P.AdditionalResults.F.FiniteSectorCoverOfVariety
import P.AdditionalResults.L.LatticeJInvariantProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P

theorem punctured_neighborhood_parametrization : PuncturedNeighborhoodParametrization := SectorCovers.local_sector_cover_holds ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds

theorem cusp_parametrization : CuspParametrization := SectorCovers.sector_cover_of_jFiber_orbits ModularUnlikelyIntersections.J.j_fiber_eq_orbit_holds

theorem local_and_cusp_covers_holds : hProductNonneg2 := dyadicDependenceExtension_of_main ModularUnlikelyIntersections.J.lattice_uniformization_holds

theorem finite_sector_cover_holds : hFirstProduct2 := finite_sector_cover_of_covers ModularUnlikelyIntersections.J.complex_structure_of_siegel_point ModularUnlikelyIntersections.J.siegel_action_properties local_and_cusp_covers_holds

end ModularUnlikelyIntersections.P
