/- Reading edition
Combines the stage hypotheses and intermediate analytic estimates to obtain the Frobenius
prime counting error bound with constant two for x ≥ 2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.A.AbelianChebotarevBoundStatements
import P.SpecialSubvarieties.A.AbelianChebotarevThreeHalvesBound
import P.SpecialSubvarieties.C.ChebotarevReductionToAbelianCase

namespace Deduction2

open NumberField IsDedekindDomain

theorem frobenius_count_bound_of_stages (H : satisfiesStageHypotheses) : chebotarevCountingBound 2 := by
  have h := ExplicitEstimates.chebotarev_bound_of_abelian (le_refl (3 / 2 : ℝ))
    (ExplicitEstimates.abelian_chebotarev_three_halves H.base_analytic_result H.internalBound H.secondInput2 H.order H.hCoprime3)
  norm_num at h
  exact h

end Deduction2
