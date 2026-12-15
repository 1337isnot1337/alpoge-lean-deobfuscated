/- Reading edition
Proves the eight-jump system reduction by feeding a seven-step lift of a growth function
into the explicit-bounds and two-variety input package.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.F.FrameHeightErrorAbsorption

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem eight_jump_system_reduction_holds : EightJumpSystemReduction := fun G hG _ G' hG' =>
  ExplicitBoundsAndTwoVarietyInputs.frame_height_bound_of_lift G G' (IteratedLift.lift (i := 7) ⟨hG, hG'⟩)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
