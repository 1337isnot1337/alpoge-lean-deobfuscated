/- Reading edition
Proves the primitive differential model step by solving a linear relation among
coefficients and checking a nonnegative logarithmic height condition.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem primitive_differential_model_step : PrimitiveDifferentialModelStep := by
  intro hI hM hA hC _ k F _ _ _ _ A B s t u v hs ht hs0 hLogHeightNonneg hCases hu hvProp hsum
  have hv' : v = -(s * u) / t := by
    field_simp
    linear_combination hsum
  refine ⟨u / t, ?_, by field_simp, ?_⟩
  · rw [hI k F] at hu hvProp ⊢
    intro P
    by_cases hu0 : u = 0
    · left; simp [hu0]
    have hw0 : u / t ≠ 0 := div_ne_zero hu0 hLogHeightNonneg
    right
    have hsub : (B - A) P = B P - A P := Finsupp.sub_apply B A P
    rw [hsub]
    rcases hCases P with h | h
    · have hvNe : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsum
        exact hu0 ((mul_eq_zero.mp hsum).resolve_left hs0)
      have hw : u / t = -v / s := by
        rw [hv']; field_simp
      rw [hw, P.order_div9 hM (neg_ne_zero.mpr hvNe) hs0, P.order_neg10 hM]
      have := (hvProp P).resolve_left hvNe
      omega
    · rw [P.order_div9 hM hu0 hLogHeightNonneg]
      have := (hu P).resolve_left hu0
      omega
  · rw [hv']; field_simp

end ArithmeticCore.ValuedFunctionFields
