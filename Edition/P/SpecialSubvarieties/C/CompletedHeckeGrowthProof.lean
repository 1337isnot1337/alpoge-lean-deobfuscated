/- Reading edition
Establishes the order 3/2 growth bound for completed Hecke L-functions by extracting an
entire completion with an exponential growth estimate from the Hecke analysis development.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.E.EntireCompletionOfWeightedNormSeries
import P.Analytic.H.HeckeSeriesPeriodicWeightDecomposition
import P.Analytic.C.CompletedHeckeFunctionGrowth
import P.Analytic.E.EntireFunctionExtensionAndGrowth

namespace Deduction2

theorem completed_hecke_growth_bound_holds : completedHeckeGrowthBound := by
  intro K _ _ c ξ hξ hCond
  obtain ⟨heckeFn, hHecke, hDataAux3, -, -, ⟨C, hC⟩, -⟩ := HeckeAnalysis.exists_completed_hecke_function c
  have h : ξ = heckeFn := HeckeAnalysis.entire_eq_of_eq_on_right_halfplane hξ hHecke fun s hs ↦ by rw [hCond s hs, hDataAux3 s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

end Deduction2
