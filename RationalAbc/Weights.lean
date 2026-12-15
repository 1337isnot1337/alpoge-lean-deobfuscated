import RationalAbc.Weights.CertificateScale
import RationalAbc.Weights.Dimension
import RationalAbc.Weights.Excess
import RationalAbc.Weights.Mean
import RationalAbc.Weights.Substitution
import RationalAbc.Weights.Support
import RationalAbc.Weights.Tail

/-!
# From harmonic balance to a polynomial with prescribed support

The mean and tail estimates show that the weighted mass of available
monomials strictly exceeds that of the equations. Changing frames and
substituting powers can only decrease the weight j pʲ on monomials.
These two facts give a nonzero polynomial with the required support
in every frame. The later conversion to vanishing is in P.M42692.
-/

namespace RationalAbcReading.WeightedCount

-- Project 11 · P.M53904 · lines 65–70 · adapted
-- Isolate the application count mean (pole tail) on line 69, supplying
-- the translated proofs from P.M29792, lines 16–19.
theorem weighted_dimension_bound : WeightedDimensionBound :=
  dimension_of_mean_and_excess mean_lower_bound (excess_of_tail tail_bound)

-- Project 11 · P.M53904 · lines 65–70 · adapted
-- Stop just before converting support into divisibility and vanishing.
theorem polynomial_with_support : Support.PolynomialWithSupport :=
  Support.polynomial_of_dimension weighted_dimension_bound
    Support.frame_weights Support.substitution_support

end RationalAbcReading.WeightedCount
