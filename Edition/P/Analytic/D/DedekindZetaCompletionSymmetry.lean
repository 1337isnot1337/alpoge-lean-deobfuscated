/- Reading edition
Applies the number-field analytic construction to obtain an entire completion of the
Dedekind zeta function invariant under s ↦ 1 − s.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.E.EntireCompletionOfWeightedNormSeries
import P.Analytic.D.DedekindZetaDualClassExpansion
import P.Analytic.D.DedekindZetaEntireFunctionalEquation

namespace Deduction2

theorem dedekind_zeta_functional_equation : dedekindZetaFunctionalEquation := fun K _ _ ↦ HeckeAnalysis.exists_entire_dedekind_xi K

end Deduction2
