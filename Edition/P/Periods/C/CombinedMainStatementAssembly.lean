/- Reading edition
Derives the combined main statement from the integral and Thue-type corollaries by
building normalized exponentials and unpacking the constant data.
-/

import P.Periods.M.MainStatementComponents
import P.Periods.N.NormalizedExponentialExistence
import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers
import P.Periods.E.EffectiveThetaHeightBoundTransfer
import P.Periods.C.ComputableUniformHeightBounds

namespace PeriodLatticeRealization

theorem combined_main_statement_of_corollaries (h : IntegralAndThueCorollaries) : CombinedMainStatement := by
  refine ⟨fun _ => exists_normalized_exponential, fun ⟨e, C, auxiliaryValue2⟩ => ?_, fun ⟨e, C, he, hC, auxiliaryValue2⟩ => ?_⟩
  · obtain ⟨M, C', t, -⟩ := (h e C auxiliaryValue2).1
    obtain ⟨D, -, p⟩ := effective_fixed_period_transfer
    exact ⟨uniform_bound_of_height_bound effective_enlarged_height_transfer t, fun g => ⟨_, (t g).1, (t g).2.1, fun d k z => ⟨_, _, p g _ d k _ _ (t g).1 (t g).2.1 z
      (t g).2.2 fun _ l => Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩, theta_height_transfer_implications.1 (uniform_bound_of_height_bound effective_enlarged_height_transfer t)⟩
  · obtain ⟨M, C', hM, hC', t⟩ := (h e C auxiliaryValue2).2 he hC
    exact ⟨computable_uniform_bound2 effective_enlarged_height_transfer t hM hC', theta_height_transfer_implications.2.1 (computable_uniform_bound2 effective_enlarged_height_transfer t hM hC'),
      theta_height_transfer_implications.2.2 M C' effective_fixed_period_transfer hM hC' t⟩

end PeriodLatticeRealization
