/- Reading edition
Combines smoothness of parts, Kähler differential spanning, étale valuation rings, and
residue separability to construct a chart from a Gauss valuation subring.
-/

module
public import P.AbelianHeights.S.SmoothPlaceFromSeparableResidue
public import P.AbelianHeights.K.KaehlerSpanAcrossBases
public import P.AbelianHeights.V.ValuationRingFormallyEtale
public import P.AbelianHeights.R.ResidueSeparabilityFromSimpleRoots

namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem chart_of_gauss_valuation : chartOfGaussValuation :=
  chartOfGaussValuation.smooth_place_of_parts chartOfGaussValuation.kaehler_span_of_generic_basis
    chartOfGaussValuation.valuation_ring_etale_of_separable chartOfGaussValuation.residue_separable_of_simple_roots

end ArithmeticCore.AbelianHeights2.Neron2
