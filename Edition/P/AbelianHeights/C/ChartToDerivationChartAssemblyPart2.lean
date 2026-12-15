/- Reading edition
Combines four component lemmas, including Gauss norm multiplicativity, to show charts from
Gauss valuations yield derivation charts.
-/

module
public import P.AbelianHeights.C.ChartToDerivationChartAssembly
public import P.AbelianHeights.T.TaylorExpansionExistence
public import P.AbelianHeights.G.GaussNormMultiplicativity
public import P.AbelianHeights.P.PolynomialMultipleViaClearedDenominators

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem chart_implies_derivation_chart : chartImpliesDerivationChart :=
  chartImpliesDerivationChart.of_transport_gauss_and_derivation chartImpliesDerivationChart.taylor_expansion_exists_holds chartImpliesDerivationChart.gaussNorm_mul2 chartImpliesDerivationChart.exists_polynomial_multiple_holds

end ArithmeticCore.AbelianHeights2.Neron2
