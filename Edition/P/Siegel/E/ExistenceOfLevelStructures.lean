/- Reading edition
Derives existence of level structures for every genus from two auxiliary inputs and the
nonexplicit pairing box lower bound, presumably by selecting reduced constants and
building theta data.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
set_option autoImplicit false

namespace Siegel2

theorem level_structure_existence : ThetaLevelExistenceFromReduction := by
  intro hBase hReduced hBoundExists g
  obtain ⟨c, hc, hDist⟩ := hReduced g
  obtain ⟨c', η, hc', hNewCLe, hη, hEtaBound⟩ := hBoundExists g c hc
  obtain ⟨M₀, hModulusCondition, hBaseEstimate⟩ := hBase g c' hc'
  refine ⟨M₀, hModulusCondition, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := hBaseEstimate M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', hNewCLe, hη, hDist, hEtaBound, hbase⟩

end Siegel2
