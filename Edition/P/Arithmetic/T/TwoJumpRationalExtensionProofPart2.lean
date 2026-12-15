/- Reading edition
Proves the two-jump bounded rational extension statement using locality of the dominating
function and imported rational place prerequisites.
-/

import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds
import P.Arithmetic.H.HeightBoundsFromEffectiveGatePart2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem two_jump_rational_extension_holds : TwoJumpBoundedRationalExtension := by
  intro A hA G hG hGBound G' hG'
  have loc : Local2 G := hA.2.2.1 G hG
  have level := HeightBoundAssembly.rational_place_prerequisites.level G (jump2 G) ⟨hGBound, fun _ => le_rfl⟩ loc.2.2.1 loc.2.2.2.1
  exact HeightBoundAssembly.rational_place_prerequisites.adjoin G (jump2 G) G' ⟨hGBound.jump2, hG'⟩ level

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
