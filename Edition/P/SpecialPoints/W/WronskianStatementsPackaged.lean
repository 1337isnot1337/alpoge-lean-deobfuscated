/- Reading edition
Packages the power sum nonvanishing, Wronskian scaling with an Ackermann-type exponent
bound, and nonvanishing polynomial completion results as named library statements.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.W.WronskianNonvanishingNearPoints

set_option autoImplicit false
namespace PureShimuraBounds2.Z.GeneralizedWronskians
theorem pow : powerSumNonvanishing := hLamPowNonneg
theorem wronskian_scaling_ack_bound : WronskianChangeOfVariables := fun s i => (exists_wronskian_change_of_frame_exponent s i).imp fun _ h => ⟨h.1.trans (scale2 (by omega) (by omega)), h.2⟩
theorem nonvanishing_wronskian_statement : GeneralizedWronskianNonvanishing := exists_nonvanishing_wronskian_with_polys
end PureShimuraBounds2.Z.GeneralizedWronskians
