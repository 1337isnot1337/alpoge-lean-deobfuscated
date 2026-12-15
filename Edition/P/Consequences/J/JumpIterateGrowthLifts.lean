/- Reading edition
Shows the base bound is a growth function, relates iterated jumps by lift relations with
additive indices, and proves an effective constant bound statement.
-/

import P.Consequences.T.TranscendenceBasesAndJacobianReduction
import P.Arithmetic.E.EffectiveVojtaBoundsAssembly

namespace ArithmeticResults.LogCotangent2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2

private theorem baseBound_isGrowth : Good (importedBaseBound E.importedConstantZero importedBlockSize) :=
  (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).1

private theorem jump_iterate_lift (i j k : ℕ) (h : i + j = k) :
    IteratedLift i (ArithmeticCore.V.Vojta.jump2^[j] (importedBaseBound E.importedConstantZero importedBlockSize)) (ArithmeticCore.V.Vojta.jump2^[k] (importedBaseBound E.importedConstantZero importedBlockSize)) :=
  ⟨baseBound_isGrowth.jump_iterate_step_bounded j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

theorem effective_constant_bound_holds : LinearArithmeticGrowthBound := by
  have hVojtaDef : importedVojtaConst = ArithmeticCore.V.Vojta.jump2^[7] (importedBaseBound E.importedConstantZero importedBlockSize) := rfl
  have hVojta : Good importedVojtaConst := by rw [hVojtaDef]; exact baseBound_isGrowth.jump_iterate_step_bounded 7
  have hsize : Size2.BoxEstimates importedVojtaConst := by rw [hVojtaDef]; exact size_holds_of_iterated_lift _ _ (jump_iterate_lift 3 4 7 rfl)
  have hquot : QuotientHeightBound (ArithmeticCore.V.Vojta.jump2^[6] (importedBaseBound E.importedConstantZero importedBlockSize)) :=
    quot_height_bound_holds _ _ (IteratedLift.lift (i := 0) (jump_iterate_lift 1 5 6 rfl))
  have hJumpSix : Size2.BoxEstimates (ArithmeticCore.V.Vojta.jump2^[6] (importedBaseBound E.importedConstantZero importedBlockSize)) := size_holds_of_iterated_lift _ _ (jump_iterate_lift 3 3 6 rfl)
  have hlift : Lift (ArithmeticCore.V.Vojta.jump2^[6] (importedBaseBound E.importedConstantZero importedBlockSize)) importedVojtaConst :=
    by rw [hVojtaDef]; exact IteratedLift.lift (i := 0) (jump_iterate_lift 1 6 7 rfl)
  have hFieldProp : Field.finiteSetHeightStatement importedVojtaConst := Field.independence_of_quotient_bounds _ _ hlift hJumpSix hquot
  have hlift' : Lift importedVojtaConst (ArithmeticCore.V.Vojta.jump2 importedVojtaConst) :=
    IteratedLift.lift (i := 0) ⟨hVojta, fun b => by rw [zero_add, Function.iterate_one]⟩
  exact LinearArithmeticGrowthBound.jacobian_reduction_of_dual_basis LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis
    (ExplicitBoundsAndTwoVarietyInputs.specialised_frame_bound_of_estimates _ _ hlift' hsize hFieldProp vojta_base_height_bound)

end ArithmeticResults.LogCotangent2
