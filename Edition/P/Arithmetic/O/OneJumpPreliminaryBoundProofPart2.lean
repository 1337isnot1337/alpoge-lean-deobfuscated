/- Reading edition
Proves the one-jump preliminary bound by applying the imported rational extension
preliminary result to a lift built from iterate-versus-jump comparisons.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem one_jump_preliminary_bound_holds : OneJumpPreliminaryBound := by
  intro A hA G' hG'
  exact ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.rational_extension_prerequisites.alg_of_size_finite_card_le2 A G'
    ⟨hA.1, fun b => (hA.1.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b).trans (hG' b)⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
