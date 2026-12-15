/- Reading edition
Instantiates the counting-to-analytic-arc statement by supplying the germ counting
hypothesis, the cone decomposition result and analyticity of power series.
-/

import P.Siegel.T.ThetaDefinabilityImpliesCounting
import P.Siegel.C.CountingGermPairsFromMatrices
import P.Siegel.R.RankOneIntegerConeDecomposition
import P.Siegel.M.MultivariatePowerSeriesAnalyticity

set_option autoImplicit false

namespace Siegel2.Count2

theorem countingImpliesAnalyticArc : Siegel2.CountingImpliesAnalyticArc := countingImpliesAnalyticArc_of exists_related_germ_pair cone_chart_cover_holds power_series_analytic_holds

end Siegel2.Count2
