/- Reading edition
Combines finite cover sheet properties with two bundled cusp-chart hypotheses on a
one-dimensional cover to assemble a further bundled cusp-chart property for functions
along cusp coordinates.
-/

import P.GeometricBounds.R.RegularityFromMeromorphicCuspData
import P.GeometricBounds.L.LogarithmicGrowthAlongCuspCharts

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

open CuspRegularityAndGrowth in
theorem cusp_chart_properties_assembly : CuspFactsFromMassGrowthAndDegree := by
  intro sh hHyp de X _ C k β e σ r hC h
  exact ⟨fun f i hf => differentiableOn_comp_cusp_chart sh hC h hf i,
    fun f hf => ⟨meromorphicAt_of_regular_cusp sh hC h, regular_of_meromorphicAt_cusps sh hC h hf⟩,
    fun φ i hφ => log_weight_diff_has_int_log_growth sh hC h hφ i, fun φ i hφ => log_weight_span_has_log_growth sh hC h hφ i,
    (de X C k β e σ r hC h).1, (de X C k β e σ r hC h).2, hHyp X C k β e σ r hC h⟩

end ArithmeticCore.MilnorWood2.ChartCover2
