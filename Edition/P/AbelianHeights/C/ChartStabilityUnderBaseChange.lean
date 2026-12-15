/- Reading edition
Combines smoothness under base change, Artinian field criteria, adjoin smoothness, fiber
valuation rings, and preserved independence to show charts persist above every place after
base change.
-/

module
public import P.AbelianHeights.S.SmoothPlaceBaseChangeAssembly
public import P.AbelianHeights.A.ArtinianSmoothLocalField
public import P.AbelianHeights.S.SmoothAdjoinCompositumProof
public import P.AbelianHeights.S.SmoothFiberValuationPrime
public import P.AbelianHeights.P.PlaceValuationSubringCharacterization
public import P.AbelianHeights.C.CompositumAlgebraicIndependence

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem chart_baseChange_stable : chartBaseChangeStable :=
  chartBaseChangeStable.smooth_place_base_change_of_parts chartBaseChangeStable.artinian_smooth_local_isField chartBaseChangeStable.smooth_adjoin_base_change chartBaseChangeStable.smooth_fiber_prime_valuation_ring
    chartBaseChangeStable.valuation_subring_eq_place_ring chartBaseChangeStable.compositum_preserves_alg_indep

end ArithmeticCore.AbelianHeights2.Neron2
