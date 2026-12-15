/- Reading edition
Combines the entire completed Hecke function and its endpoint vanishing properties with
polynomial growth of the regularized L-series to establish the analytic continuation
statement.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.E.EntireCompletionOfWeightedNormSeries
import P.Analytic.H.HeckeSeriesPeriodicWeightDecomposition
import P.Analytic.C.CompletedHeckeFunctionGrowth
import P.Analytic.H.HeckeLFunctionPolynomialGrowth

namespace Deduction2

theorem character_result : heckeAnalyticContinuation := by
  intro K _ _ c
  obtain ⟨ξ, hξ, hXiProp, hnp, -⟩ := HeckeAnalysis.exists_completed_hecke_function c
  exact ⟨⟨ξ, hξ, hXiProp, hnp⟩, HeckeAnalysis.exists_entire_regularized_lseries c⟩

end Deduction2
