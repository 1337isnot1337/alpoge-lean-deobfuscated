/- Reading edition
Uses the assumed size estimate and growth properties of successive jump iterates to
establish the combined growth statement.
-/

module
public import P.Arithmetic.G.GrowthThresholdsForBoxAndFieldBounds
public import P.Vojta.E.EffectiveHomogeneousIdealRelations
public import P.Vojta.H.HomogeneousMapHeightFromRelations

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta

theorem combined_growth_of_size_bound (size : ThreeJumpBoxEstimates) : EightJumpReductionEstimate := by
  intro G hG hC G' hG'
  have h3 : Good (jump2^[3] G) := hG.jump_iterate_step_bounded 3
  have h4 : Good (jump2^[4] G) := hG.jump_iterate_step_bounded 4
  have hZeroTerm : ExplicitBoundsAndTwoVarietyInputs.polynomialFamilyBounds (jump2^[4] G) := by
    refine ExplicitBoundsAndTwoVarietyInputs.homogeneous_relations_of_box_bounds _ _ ⟨h3, fun b => ?_⟩ (size G hG hC _ fun _ => le_rfl)
    have := h3.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
    rw [pow_one, ← Function.iterate_succ_apply' jump2] at this
    exact this
  refine ExplicitBoundsAndTwoVarietyInputs.map_height_of_homogeneous_relations _ _ ⟨h4, fun b => ?_⟩ hZeroTerm
  have := h4.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump2] at this
  exact this.trans ((hG.jump_iterate_mono 5 3 b).trans (hG' b))

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
