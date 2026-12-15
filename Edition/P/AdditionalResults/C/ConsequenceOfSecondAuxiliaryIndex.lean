/- Reading edition
Extracts a nonvanishing power condition from the second auxiliary index hypothesis and
combines it with the supplied parameter data to derive the target condition.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

theorem Siegel2.AnalyticInputs2.consequence_of_second_aux_index : Siegel2.SecondAuxIndex → Siegel2.DefiningMatrixHeightBound := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, hLBound, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨hLBound, hB.ratIndicator, fun x _ hT hP => hB.image x hT hP⟩
