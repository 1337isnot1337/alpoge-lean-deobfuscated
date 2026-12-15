/- Reading edition
Derives the critical-line assertion for Dirichlet L-functions from the Dedekind zeta
hypothesis and combines both to establish the stage hypotheses.
-/

import Mathlib
import P.SpecialSubvarieties.S.StageHypothesesAssembly
import P.SpecialSubvarieties.D.DirichletGRHFromDedekindRiemann

namespace Deduction2

theorem dirichlet_grh_of_internal_erh (h : internalERH) : dirichletGRH :=
  PairBounds2.dirichlet_grh_of_internal_erh h

theorem stage_hypotheses_of_internal_erh (h : internalERH) : satisfiesStageHypotheses :=
  stage_hypotheses_of_grh_erh (dirichlet_grh_of_internal_erh h) h

end Deduction2
