/- Reading edition
Combines eventual theta level inputs with realizability results to establish the eventual
frame height lower bound for genus at least two and every positive ε.
-/

module
public import P.AbelianHeights.F.FrameHeightLowerBoundViaThetaMonomials
public import P.AbelianHeights.T.ThetaChartTransformationInvariance
public import P.AbelianHeights.S.SiegelReductionIntoFundamentalSetPart2
public import P.AbelianHeights.L.LevelHypothesesFrameData

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem eventual_theta_level_inputs : eventualThetaJacobianProperties := frame_data_eventually siegel_reduction_constant

theorem eventual_frame_height_lower : eventualFrameHeightLowerBound :=
  eventual_frame_height_lower_bound (frame_det_reduction_of_uniform siegel_reduction_constant)
    (frame_algebra_level_bound_of_hyp eventual_theta_level_inputs)

end ArithmeticCore.AbelianHeights2
