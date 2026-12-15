/- Reading edition
Compares two imported kappa constants and shows every number field element lies within an
explicit exponential distance of an algebraic integer at all infinite places via an
approximation lemma.
-/

module
public import P.Roth.D.DiscriminantControlledArithmeticBounds
public import P.Roth.I.IntegralApproximationAtInfinitePlaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem rounding_constant_le_base_constant (d : ℕ) : integralApproximationDegreeFactor d ≤ discriminantHeightConstant d := by
  unfold integralApproximationDegreeFactor discriminantHeightConstant
  nlinarith

theorem integer_rounding_bound : IntegralApproximationBound := by
  intro d F _ _ hd x
  obtain ⟨a, ha, haEmbedding⟩ := archimedean_integer_approximation d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hOneAddLogDiscrNonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (integralApproximationDegreeFactor d : ℝ) ≤ discriminantHeightConstant d := by exact_mod_cast rounding_constant_le_base_constant d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (integralApproximationDegreeFactor d * (1 + Real.log |(discr F : ℝ)|)) := haEmbedding w
    _ ≤ Real.exp (discriminantHeightBound F d) := by
        rw [Real.exp_le_exp, discriminantHeightBound]
        exact mul_le_mul_of_nonneg_right hC hOneAddLogDiscrNonneg

end ArithmeticCore.Roth2.Subspace2
