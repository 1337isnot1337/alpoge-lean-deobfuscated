/- Reading edition
Proves the derivation rank step by comparing upper companion data of two frames through
order relations between their chosen derivations and generators.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem derivation_rank_step : DerivationRankStep := by
  intro hO k F _ _ _ _ Φ Ψ P f
  unfold Frame.residue4
  congr 1
  have h1 := hO k F Ψ.D Φ.D Ψ.x Ψ.hD
  have h2 := hO k F Φ.D Ψ.D Φ.x Φ.hD
  have ha : Φ.D P.uniformizer5 = Φ.D Ψ.x * Ψ.D P.uniformizer5 := by
    conv_lhs => rw [h1]
    rfl
  have hb : Ψ.D Φ.x * Φ.D Ψ.x = 1 := by
    have := Ψ.hD
    conv_lhs at this => rw [h2]
    exact this
  have hDNe : Φ.D Ψ.x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb; exact zero_ne_one hb
  have hc : Ψ.D Φ.x = (Φ.D Ψ.x)⁻¹ := eq_inv_of_mul_eq_one_left hb
  rw [ha, hc]
  ring

end ArithmeticCore.ValuedFunctionFields
