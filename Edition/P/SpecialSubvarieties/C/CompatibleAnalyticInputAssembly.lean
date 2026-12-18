/- Reading edition
Dedekind ERH gives the zero-free region with δ = 1/2. Combine the Frobenius count
with the effective prime bound to obtain the second field, with exponent 24.
-/

import P.SpecialSubvarieties.E.EffectiveChebotarevPrimeCounting
import P.SpecialSubvarieties.E.ExplicitFrobeniusCountFromStages
import P.AuxiliaryBounds.S.StageHypothesesFromFieldCriterion

theorem EffectiveChebotarev.both_of_compatible (H : Deduction2.ChebotarevAnalyticInputs) : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.dedekindZeros K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, EffectiveChebotarev.conclusion_of_effective_chebotarev (Deduction2.frobenius_count_bound_of_stages H)⟩
theorem EffectiveChebotarev.both : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds := EffectiveChebotarev.both_of_compatible Deduction2.Compatibility.chebotarev_analytic_inputs
