/- Reading edition
Proves the reduction step showing that a function field element integral at every place is
a constant, arguing by contradiction from a nonzero element with no poles.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem integral_constants_step : IntegralConstantsStep := by
  intro auxLemma hM hA hC hR k F _ _ _ _ a ha
  by_contra hNonzero
  push_neg at hNonzero
  have ha0 : a ≠ 0 := fun h => hNonzero 0 (by simp [h])
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hNonzero c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨P, hP⟩ := auxLemma k F a⁻¹ hinv
  rw [P.valuation_order_inv hM ha0] at hP
  have := (ha P).resolve_left ha0
  omega

end ArithmeticCore.ValuedFunctionFields
