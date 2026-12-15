/- Reading edition
Shows a growth function lifts to its seventh jump and its ninety-nine iterates are below
the eighth jump, deriving the eight-jump two-variety statement from the seven-jump
combined hypothesis.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.H.HeightBoundForQuotientRepresentations
public import P.Vojta.T.TangentSystemsWithQuotientCoordinates

public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

namespace EightJumpTwoVarietyStatement

theorem lift_seven_jumps {G : ℕ → ℕ} (hG : Good G) : Lift G (jump2^[7] G) := by
  refine ⟨hG, fun b => ?_⟩
  have h := hG.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG.jump_iterate_mono 1 6 b)

theorem seven_jump_iterate_le_eight_jump {G : ℕ → ℕ} (hG : Good G) (b : ℕ) :
    (jump2^[7] G)^[99] b ≤ jump2^[8] G b := by
  have h := (hG.jump_iterate_step_bounded 7).iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump2 7 G]

end EightJumpTwoVarietyStatement

open EightJumpTwoVarietyStatement in
theorem of_seven_jump_combined (all : SevenJumpCombinedHypothesis) : EightJumpTwoVarietyStatement := by
  intro G hG hc G' hG'
  exact ExplicitBoundsAndTwoVarietyInputs.quotient_bound_of_tangent_estimates (jump2^[7] G) G'
    ⟨hG.jump_iterate_step_bounded 7, fun b => (seven_jump_iterate_le_eight_jump hG b).trans (hG' b)⟩
    (quot_height_bound_holds G _ (lift_seven_jumps hG)) (all G hG hc _ fun _ => le_rfl).1

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
