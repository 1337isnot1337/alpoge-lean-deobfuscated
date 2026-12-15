/- Reading edition
Compares two explicit constants to obtain an algebraic integer approximating a given
number field element within a uniform bound at every infinite place.
-/

import P.ExplicitBounds.N.NumberFieldExplicitArithmeticBounds
import P.ExplicitBounds.I.IntegralApproximationOfMixedVectors
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open _root_.NumberField

theorem kappa32_le_kappa3 (d : ℕ) : integralApproximationDegreeFactor d ≤ importedKappa3 d := by
  unfold integralApproximationDegreeFactor importedKappa3
  nlinarith

theorem exists_integer_close_at_all_places : IntegerRoundingBound := by
  intro d F _ _ hd x
  obtain ⟨a, ha, haEmbedding⟩ := integral_approximation_bound d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hOneAddLogDiscrNonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (integralApproximationDegreeFactor d : ℝ) ≤ importedKappa3 d := by exact_mod_cast kappa32_le_kappa3 d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (integralApproximationDegreeFactor d * (1 + Real.log |(discr F : ℝ)|)) := haEmbedding w
    _ ≤ Real.exp (discLogBound F d) := by
        rw [Real.exp_le_exp, discLogBound]
        exact mul_le_mul_of_nonneg_right hC hOneAddLogDiscrNonneg

end ArithBounds.SubspaceTheorem2
