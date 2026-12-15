/- Reading edition
Uses the established functional equation to derive the internal Dedekind zeta hypothesis
from the field criterion and hence obtain all stage hypotheses.
-/

import Mathlib
import P.SpecialSubvarieties.S.StageHypothesesFromDedekindERH
import P.SpecialSubvarieties.D.DedekindERHFromFieldCriterion
import P.ZeroEstimates.Z.ZeroFreeRegionsForDedekindZeta

namespace Deduction2

theorem internal_erh_of_field_criterion (h : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH :=
  PairBounds2.internal_erh_of_field_criterion base_analytic_result h

theorem stage_hypotheses_of_field_criterion (h : ZeroEstimates.dedekindZeroFreeRightOfHalf) : satisfiesStageHypotheses :=
  stage_hypotheses_of_internal_erh (internal_erh_of_field_criterion h)

end Deduction2
