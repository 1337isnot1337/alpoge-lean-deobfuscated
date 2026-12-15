/- Reading edition
Derives a uniform bound from the supplied flag weight hypothesis by choosing an explicit
growth function depending on the size parameter.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.F.FlagWeightBoundsByDimensionInduction

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FlagWeightBounds.W
open UniformPoints2.W

theorem uniform_flag_bound_of_step (approximation_of_height_criteria : UniformPoints2.W.ApproximationBoundSuccessor) : UniformPoints2.W.UniformApproximationBound := by
  unfold UniformPoints2.W.UniformApproximationBound UniformPoints2.W.HasUniformBound
  refine ⟨fun s => ackIterate 6 (5 * s + 1) s, fun s => ?_, fun s n => ?_⟩
  · have hb : Control 7 1 s (5 * s + 1) := Control.isLinearApproach_succ_of_le_sq (by have := le_ack_iterate (k := 7) (j := 0) (x := s); nlinarith [Nat.mul_le_mul this this, Nat.le_mul_self s]) (by norm_num)
    exact (Control.ultrafilterProd (k := 6) le_rfl (Control.pairSub (a := s)) hb).mono (by norm_num)
  · by_cases e : n ≤ s
    · exact flag_weights_mono (flag_weights_explicit_bound approximation_of_height_criteria n s) (ack_iterate_mono le_rfl (by omega) le_rfl)
    · exact flag_weights_of_size_lt_dimension (by omega)

end UniformPoints2.FlagWeightBounds.W
