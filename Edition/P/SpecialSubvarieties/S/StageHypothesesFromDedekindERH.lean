/- Reading edition
Deduce Dirichlet GRH from Dedekind ERH and use both results
to supply the analytic inputs for the Chebotarev estimate.
-/

import Mathlib
import P.SpecialSubvarieties.S.StageHypothesesAssembly
import P.SpecialSubvarieties.D.DirichletGRHFromDedekindRiemann

namespace Deduction2

theorem dirichlet_grh_of_internal_erh (h : internalERH) : dirichletGRH :=
  PairBounds2.dirichlet_grh_of_internal_erh h

theorem chebotarev_inputs_of_dedekind_erh (h : internalERH) : ChebotarevAnalyticInputs :=
  chebotarev_inputs_of_dirichlet_grh_and_erh (dirichlet_grh_of_internal_erh h) h

end Deduction2
