/- Reading edition
Transfers a bounded rational function integrality statement and eventual graded submodule
growth conditions between two formulations by direct implication.
-/

import P.PureShimura.G.GoodReductionIntermediateStatements
import P.PureShimura.T.ThetaHeightBoundStatementInterfaces

namespace ZilberPinkReduction
open PureShimura2
theorem bounded_quotient_integral (h : Z.BoundedQuotientIntegralOver) : isBoundedMeasurable2.BoundedQuotientIntegralOver := h
theorem boundedMeasurable_holds (h : Z.stabilizes) : isBoundedMeasurable2.stabilizes := h
end ZilberPinkReduction
