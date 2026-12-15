/- Reading edition
Characterizes membership in the space of sections of a divisor by checking order bounds at
every place, using induction over the spanning set.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

theorem sections_membership_step : SectionsMembershipStep := by
  intro hM hA hC k F _ _ _ _ E f
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact Or.inl rfl
    | add x y _ _ hx hy => intro P; exact hA k F P _ x y (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      rw [Algebra.smul_def]
      by_cases hc : c = 0
      · left; simp [hc]
      · rcases hx P with h | h
        · left; simp [h]
        · right; rw [P.order_const_mul hM hC hc]; exact h
  · intro h
    exact Submodule.subset_span h

end ArithmeticCore.ValuedFunctionFields
