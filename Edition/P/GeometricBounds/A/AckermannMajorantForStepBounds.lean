/- Reading edition
Combines marked height and auxiliary bounds after thirteen growth jumps and bounds
fourteen jumps of the initial growth function by the nineteenth Ackermann function.
-/

import P.GeometricBounds.M.MarkedFiltrationHeightBoundFramework
import P.GeometricBounds.T.ThreeStepParameterRelaxation
import P.GeometricBounds.E.ExplicitUniformConeHeightBound

namespace ArithmeticCore.MilnorWood2.StepBounds
open V V.Vojta Divisor2 CombinedExplicitBoundsForm

theorem step_bounds_after_thirteen_jumps (jump_iterate_step_bounded : UniformMarkedHeightBound) (three_step_transfer : EvalHeightRestricts) : HoldsAbove (jump2^[13] (ack 4)^[5]) PairHeightWith2 := by
  have h := ack_four_iterate_is_growth.jump_iterate_step_bounded 10
  have height := Cone.ten_jump_cone_height_reduction CombinedExplicitBoundsForm.log_jacobian_and_span_steps Cone.cone_height_reduction_steps ack_four_iterate_is_growth Cone.towerBound_le_ack
    AtlasAssembly.explicit_tangent_and_radical_bounds.1 _ fun _ => le_rfl
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[13] G = f (f (f (f^[10] G))) := fun _ _ => rfl
  rw [three]
  generalize jump2^[10] (ack 4)^[5] = G at h height
  exact fun _ le => uniform_bounds_of_lift ArithmeticModel.finite_place_facts three_step_transfer
    ⟨h.jump2.jump2, fun s => (h.jump2.jump2.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) s).trans (le s)⟩ (jump_iterate_step_bounded G h height)

theorem fourteen_jumps_le_ack_nineteen (s : ℕ) : jump2^[14] (ack 4)^[5] s ≤ ack 19 (s + 5) := by
  rw [Nat.add_comm]
  exact (iterate_amplify_le_ack_iterate (fun _ => le_rfl) 14 s).trans (iterate_ack_le_ack_succ 18 5 s)

end ArithmeticCore.MilnorWood2.StepBounds
