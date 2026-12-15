/- Reading edition
Combines two families of estimates to establish concentration bounds for unary theta
values at fundamental-domain points for sufficiently large primes.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates
public import P.Arithmetic.U.UnaryThetaL1GaussianBound
public import P.Arithmetic.U.UnaryThetaL2LowerBound
public import P.Arithmetic.G.GaussianResidueClassSquareBound
public import P.Arithmetic.T.ThetaConcentrationAssembly
public import P.Arithmetic.U.UnaryThetaCorrelationExpansion
public import P.Arithmetic.T.TwistedGaussianSumBound
public import P.Arithmetic.A.AmbiguityDichotomyProof
public import P.Arithmetic.U.UnaryThetaConcentrationAssembly

@[expose] public section

namespace ArithmeticResults

open ArithmeticCore.ExtendedVars.HasNormalizerImage

theorem unary_theta_concentration_bounds2 : ArithmeticResults.UnaryThetaConcentrationBounds :=
  unary_theta_concentration_bounds
    (theta_concentration_of_estimates unary_theta_l1_bound unary_theta_l2_lower_bound gaussian_residue_sum_sq_le)
    (ambiguity_dichotomy_assembly unary_theta_correlation_expansion twisted_gaussian_sum_bound unary_theta_l2_lower_bound)

end ArithmeticResults
