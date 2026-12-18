/- Reading edition
Deduce the general counting estimate with constant 2 from the abelian estimate with
constant 3/2. Five analytic inputs suffice here. The Dirichlet GRH field is unused.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.A.AbelianChebotarevBoundStatements
import P.SpecialSubvarieties.A.AbelianChebotarevThreeHalvesBound
import P.SpecialSubvarieties.C.ChebotarevReductionToAbelianCase

namespace Deduction2

open NumberField IsDedekindDomain

theorem frobenius_count_bound_of_stages (H : ChebotarevAnalyticInputs) : chebotarevCountingBound 2 := by
  have h := ExplicitEstimates.chebotarev_bound_of_abelian (le_refl (3 / 2 : ℝ))
    (ExplicitEstimates.abelian_chebotarev_three_halves H.zetaFunctionalEquation H.dedekindZeros H.heckeContinuation H.order H.galoisRealization)
  norm_num at h
  exact h

end Deduction2
