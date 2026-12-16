/- Reading edition
Use the functional equation to obtain Dedekind ERH from nonvanishing right
of the critical line. This supplies the analytic inputs for Chebotarev.
-/

import Mathlib
import P.SpecialSubvarieties.S.StageHypothesesFromDedekindERH
import P.SpecialSubvarieties.D.DedekindERHFromFieldCriterion
import P.ZeroEstimates.Z.ZeroFreeRegionsForDedekindZeta

namespace Deduction2

theorem internal_erh_of_field_criterion (h : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH :=
  PairBounds2.internal_erh_of_field_criterion dedekind_zeta_functional_equation h

theorem chebotarev_inputs_of_dedekind_zero_free_region (h : ZeroEstimates.dedekindZeroFreeRightOfHalf) : ChebotarevAnalyticInputs :=
  chebotarev_inputs_of_dedekind_erh (internal_erh_of_field_criterion h)

end Deduction2
