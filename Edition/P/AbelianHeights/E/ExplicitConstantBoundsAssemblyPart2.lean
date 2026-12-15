/- Reading edition
Assembles previously established lemmas into explicit level bounds, theta bounds at
specific small levels, and a tower-type estimate for all auxiliary constants.
-/

import P.AbelianHeights.T.ThetaLevelConstantsAndAssemblyPart2
import P.AbelianHeights.T.TripleExponentialBelowAckermannPart2
import P.AbelianHeights.P.PowerBelowAckermannShiftPart2
import P.AbelianHeights.S.SecondConstantAckermannBoundPart2
import P.AbelianHeights.G.GaussianSumCountBoundPart2
import P.AbelianHeights.T.ThetaTransformationLinearRigidityPart2
import P.AbelianHeights.T.ThetaMultiplierLevelTwelvePart2
import P.AbelianHeights.T.ThetaTransformMultiplierContinuityPart2
import P.AbelianHeights.T.ThetaLevelSymplecticTransformationPart2
import P.AbelianHeights.E.ExponentialLatticeSumBoundPart2
import P.AbelianHeights.T.ThirdConstantAckermannBoundPart2
import P.AbelianHeights.G.GaussianLatticeCountBoundPart2
import P.AbelianHeights.T.ThetaSignCharacterLevelTwoPart2
import P.AbelianHeights.T.ThetaMultiplierLevelFourPart2
import P.AbelianHeights.A.AckermannBoundAssemblyPart2
import P.AbelianHeights.L.LevelConstantLowerBoundPart2
import P.AbelianHeights.A.AckermannPeriodLatticeBoundPart2
import P.AbelianHeights.A.AckermannFactorialDominancePart2
import P.AbelianHeights.E.ExplicitLevelBoundEstimatesPart2
import P.AbelianHeights.T.ThetaNonvanishingBeyondLevelBoundPart2


namespace ArithmeticCore.AbelianHeights2

theorem level_bound_holds : nonvanishingAtReductionLevel :=
  nonvanishing_reduction_level_of_large theta_nonvanishing_of_level_ge

theorem theta_level_doubling_bound : thetaTransformDoubleLevel :=
  theta_double_level_of_character theta_level_transformation
    theta_multiplier_continuous

theorem theta_bound_level_two_four :
    ∀ g : ℕ, 0 < 4 ∧ FaltingsHeightBounds.ContinuousThetaTransformAtLevel g 2 4 :=
  theta_transform_level_four theta_level_transformation
    theta_multiplier_continuous

theorem theta_bound_of_injective_nonvanishing (hInj : thetaEvenLevelEquivTranslate)
    (hnz : EvenLevelThetaNonvanishing) : thetaTransformLevelTwelve :=
  theta_level_twelve_of_inputs theta_linear_rigidity_of_injectivity theta_level_two_transform
    theta_multiplier_level_four multiplier_square_eq_det_of_twelve_dvd hInj hnz

theorem theta_bound_level_twelve (hInj : thetaEvenLevelEquivTranslate)
    (hnz : EvenLevelThetaNonvanishing) :
    ∀ g : ℕ, 0 < 12 ∧ FaltingsHeightBounds.TransformDeterminantNormalized g 12 :=
  theta_level_twelve_all_genus theta_linear_rigidity_of_injectivity theta_level_two_transform
    theta_multiplier_level_four multiplier_square_eq_det_of_twelve_dvd hInj hnz

theorem explicit_tower_constant_bounds : AckermannBoundsPackage :=
  ackermann_bounds_package_of_inputs triple_exp_le_ack_four pow_le_ack_shift lattice_exp_sum_le_three_pow
    constant_lower_bound_holds count_bound2 poly_count_bound
    level_bound_le_tower second_constant_ack_bound third_constant_ack_bound
    ack_bound_period_lattice ack_bound_ge_one ackermann_bound_assembly

end ArithmeticCore.AbelianHeights2
