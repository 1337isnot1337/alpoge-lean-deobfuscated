/- Reading edition
Combines a projection lemma with the injectivity of base-(δ+1) digit encodings to
establish the analytic projection statement for vanishing relations among monomials.
-/

import Mathlib
import P.AdditionalResults.N.NormalizedMonomialProjectionReduction
import P.AdditionalResults.D.DigitExpansionInjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H

theorem projection_statement_holds : ModularUnlikelyIntersections.H.UniformPolynomialEstimates :=
  ModularUnlikelyIntersections.H.projection_hypersurface_of_correction ModularUnlikelyIntersections.H.digitEncoding_injective_holds

end ModularUnlikelyIntersections.H
