/- Reading edition
Combines bounded step estimates, a three-step transfer and monotone jump iterates to prove
pointed and ideal reduction height bounds with Ackermann-type constants.
-/

import P.GeometricBounds.M.MordellTowerStepBounds
import P.GeometricBounds.A.AckermannMajorantForStepBounds
import P.GeometricBounds.T.ThreeStepTransferAssembly

namespace ArithmeticCore.MilnorWood2

theorem ackermann_reduction_bounds : AckermannReductionBounds :=
  StepBounds.step_bounds_after_thirteen_jumps StepBounds.jump_iterate_step_bounded StepBounds.Divisor2.three_step_transfer _ fun s =>
    (CombinedExplicitBoundsForm.ack_four_iterate_is_growth.jump_iterate_mono 13 1 s).trans (StepBounds.fourteen_jumps_le_ack_nineteen s)

end ArithmeticCore.MilnorWood2
