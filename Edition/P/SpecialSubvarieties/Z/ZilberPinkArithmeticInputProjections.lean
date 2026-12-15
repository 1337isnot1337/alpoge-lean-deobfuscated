/- Reading edition
Extracts a uniform Dedekind zeta zero-free region and a bounded Frobenius prime condition
from a shared hypothesis package.
-/

import P.SpecialSubvarieties.Z.ZeroFreeRegionFrobeniusInputs
import P.PureShimura.Z.ZilberPinkReductionInputs
import P.PureShimura.E.EffectiveArithmeticInputStatements

namespace ZilberPinkReduction
theorem finite_coord_valuations_below_one (h : AnalyticNumberTheoryInputs.OrthogonalToBoth) : PureShimura2.UniformDedekindZetaZeroFreeRegion := h.finite_coord_valuations_below_one
theorem selectCoordinateBlock (h : AnalyticNumberTheoryInputs.OrthogonalToBoth) : PureShimura2.E.BoundedFrobeniusPrime := h.ch
end ZilberPinkReduction
