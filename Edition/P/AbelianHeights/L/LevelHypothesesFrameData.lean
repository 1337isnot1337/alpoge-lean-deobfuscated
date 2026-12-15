/- Reading edition
Derives frame data for theta functions from the level hypotheses and shows such data
exists for all sufficiently large levels divisible by four.
-/

module
public import P.AbelianHeights.T.ThetaJacobianAlgebraFiniteness
public import P.AbelianHeights.R.RationalIntegralityOfThetaFunctions
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

theorem frame_data_of_level_hyp {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) : thetaJacobianProperties g M :=
  ⟨thetaJacobianModuleFinite_of_admissible hL, theta_jacobian_trdeg_le_of_admissible hL, theta_jacobian_homogeneous_decomp g M,
    rational_integrality_of_level hL, level_structure_scalar_descent hL.scaled_adjoint_product_nonneg⟩

theorem frame_data_eventually (h : UniformThetaChartReduction) : eventualThetaJacobianProperties := by
  intro g
  obtain ⟨c, M₀, hEventualBound⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hle h4 => frame_data_of_level_hyp (hEventualBound M hle hM h4)⟩

end ArithmeticCore.AbelianHeights2
