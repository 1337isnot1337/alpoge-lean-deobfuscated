/- Reading edition
Project the uniform zero-free region and the polynomial Frobenius prime
estimate from the analytic hypotheses used in the Zilber–Pink reduction.
-/

import P.SpecialSubvarieties.Z.ZeroFreeRegionFrobeniusInputs
import P.PureShimura.Z.ZilberPinkReductionInputs
import P.PureShimura.E.EffectiveArithmeticInputStatements

namespace ZilberPinkReduction
theorem dedekind_zero_free_region (h : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds) : PureShimura2.UniformDedekindZetaZeroFreeRegion := h.zeroFreeRegion
theorem bounded_frobenius_prime (h : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds) : PureShimura2.E.BoundedFrobeniusPrime := h.ch
end ZilberPinkReduction
