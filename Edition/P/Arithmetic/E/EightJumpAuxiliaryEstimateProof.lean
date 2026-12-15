/- Reading edition
Proves the eight-jump auxiliary estimate by cutting a step via a universal polynomial,
bounding ninety-nine iterates by one jump of a growth function.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
import P.Vojta.S.SumProductStateReduction

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem eight_jump_auxiliary_estimate_holds : EightJumpAuxiliaryEstimate := by
  intro G hG _ G' hG'
  refine state_reduction_of_lift G G' ⟨hG, fun b => ?_⟩
  have h₁ : G^[99 ^ 1] b ≤ jump2 G b := hG.iterate_le_of_le_ninety_nine (by norm_num) b
  rw [pow_one] at h₁
  exact h₁.trans ((hG.jump_iterate_mono 1 7 b).trans (hG' b))

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
