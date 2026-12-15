/- Reading edition
Proves the convex frame parametrization statement, giving an open convex domain mapped
bijectively and analytically onto the target set, starting from membership of one in the
generated submodule.
-/

import P.AdditionalResults.V.ValuationControlAssignments
import P.AdditionalResults.S.SubmodulePowerDenominatorBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.TranscendenceDescentArguments
open Submodule Set BoxReductionAssembly
theorem convex_frame_parametrization_proof : UniformBounds2.DerivationFiltrationBound := by
  intro Ω R _ _ _ _ M x θ hThetaSpec x1 top τ _ δ V ρ hδ fg
  have o : 1 ∈ toFamily2 Ω x := subset_span x1
  obtain ⟨c, d, d0, d1, h⟩ := exponent_arith_bound x rfl o top hThetaSpec δ hδ fg
  refine ⟨3 * c * ρ, d ^ (3 * (ρ - 0)), pow_ne_zero _ d0, fun l => ⟨fun i => (toFamily2 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ l * d ^ (3 * (ρ - i)))), ?_, ?_, 1, one_mem_pow2 o _, mul_one _⟩⟩
  · rintro i hi v hvMem _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h l (3 * (ρ - (i + 1))) (3 * c * i) v hvMem u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ l)) (mem_pow_of_le o (mul_mem_pow_add2 (pm d1 (3 * (i + t - i))) hu) (j := 3 * c * (i + t)) (by rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring)))
    rw [← mul_assoc] at this
    exact this
end UniformBounds2.TranscendenceDescentArguments
