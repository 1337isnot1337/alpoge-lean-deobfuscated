/- Reading edition
Derives the three-jump effective conclusion by applying the imported effective gate from
period bounds to a growth function and any function dominating its third jump.
-/

import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
import P.Arithmetic.C.ComputableHeightBoundsFromPeriodsPart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem three_jump_effective_conclusion_holds : ThreeJumpEffectiveConclusion := by
  intro G hG hc G' h
  exact ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.effective_gate_of_period_bounds G G' ⟨hG, h⟩ hc

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
