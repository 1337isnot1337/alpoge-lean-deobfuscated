/- Reading edition
Constructs the joint hypothesis from compatible analytic data using the positive constant
1/2, then supplies the established compatibility result.
-/

import P.SpecialSubvarieties.E.EffectiveChebotarevPrimeCounting
import P.SpecialSubvarieties.E.ExplicitFrobeniusCountFromStages
import P.AuxiliaryBounds.S.StageHypothesesFromFieldCriterion

theorem EffectiveChebotarev.both_of_compatible (H : Deduction2.satisfiesStageHypotheses) : AnalyticNumberTheoryHypotheses.OrthogonalToBoth := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.internalBound K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, EffectiveChebotarev.conclusion_of_effective_chebotarev (Deduction2.frobenius_count_bound_of_stages H)⟩
theorem EffectiveChebotarev.both : AnalyticNumberTheoryHypotheses.OrthogonalToBoth := EffectiveChebotarev.both_of_compatible Deduction2.Compatibility.stage_hypotheses_hold
