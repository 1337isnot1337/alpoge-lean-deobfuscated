/- Reading edition
Assembles the pair-score, conductor-sum, twisted-reduction, discriminant-ratio,
root-height, and superelliptic results into the bundled auxiliary-parameter estimates
structure for the curves module.
-/

import P.GeometricBounds.C.ConductorSumExtensionLowerBound
import P.GeometricBounds.T.TwistedGoodReductionFromDiscriminant
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.L.LocalPairScoreHeightBounds
import P.GeometricBounds.A.AffineInvarianceOfPointSeparation
import P.GeometricBounds.D.DiscriminantImpliesLocalPairRatio
import P.GeometricBounds.T.ThueToSuperellipticHeightBound

namespace ArithmeticCore.MilnorWood2.Curves2

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  baseData14 := pair_score_bounds
  comparisonData5 := conductor_sum_lower_bound
  leftInput3 := discr_implies_twisted_reduction
  rightInput3 := discr_implies_pair_ratio
  compareInputs := curve_criterion_of_auxiliary_bounds
  firstConclusion := root_height_bound_of_valuation_bounds
  secondConclusion := thue_implies_superelliptic_bound

end ArithmeticCore.MilnorWood2.Curves2
