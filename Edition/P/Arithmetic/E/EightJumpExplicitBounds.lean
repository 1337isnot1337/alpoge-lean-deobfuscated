/- Reading edition
Derives the eight-step growth statement by applying the explicit bounds and two-variety
inputs to the seventh iterate of the growth jump.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.N.NonvanishingOfBlockHomogenization
public import P.Vojta.G.GrowthIterationAndJumpClosure

public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem eight_jump_explicit_bounds : EightJumpSystemBound := by
  intro G hG _ G' hG'
  refine ExplicitBoundsAndTwoVarietyInputs.system_exceptional_of_boundary (jump2^[7] G) G' ⟨hG.jump_iterate_step_bounded 7, fun b => ?_⟩
  have h := (hG.jump_iterate_step_bounded 7).iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump2 7 G] at h
  exact h.trans (hG' b)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
