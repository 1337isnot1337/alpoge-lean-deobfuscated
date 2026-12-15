/- Reading edition
Combines the low-rank counting bound, the lower count of supported tuples, and the span
rank bound to establish the statement producing polynomial relations among monomials.
-/

import Mathlib
import P.AdditionalResults.K.KernelTestPolynomialConstruction
import P.AdditionalResults.E.ExponentTupleCountingBounds
import P.AdditionalResults.M.MonomialSpanRankBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H

theorem kernel_test_statement_holds : ModularUnlikelyIntersections.H.HeightBoundStatement4 :=
  ModularUnlikelyIntersections.H.kernel_test_of_counts ModularUnlikelyIntersections.H.lowRank_count_holds ModularUnlikelyIntersections.H.supported_count_holds ModularUnlikelyIntersections.H.rank_bound_holds

end ModularUnlikelyIntersections.H
