/- Reading edition
Combines a uniform isogeny index bound with computable theta bounds to give computable
period presentations, and derives the tangent-to-presentations implication from effective
height transfer.
-/

import P.Periods.C.ComputablePeriodLatticePresentations
import P.Periods.I.IsogenyIndexAndLatticeFiniteness
import P.Periods.T.ThetaHeightBoundsForPolarizationClasses
import P.Periods.F.FourfoldPeriodFieldDegreeBounds
import P.Periods.E.EffectiveEightfoldPeriodLatticeTransfer
import P.Periods.C.CountingPeriodLatticesFromThetaHeights
import P.Periods.C.ComputableDivisibleThetaLevels
import P.Periods.C.ComputableBoundsFromFourfoldBlocks
import P.Periods.C.ComputableEndomorphismIdempotentBound
import P.Periods.E.EffectiveThetaHeightBoundTransfer

namespace PeriodLatticeRealization

open Matrix

theorem computable_period_presentations_of_bounds (p : UniformIsogenyIndexBound) (q : ComputableFixedThetaBounds) : ComputablePeriodPresentations := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ periodLattice3 Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, hSpec⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, hSpec⟩

theorem tangent_implies_period_presentations : TangentImpliesPeriodPresentations := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := exists_computable_divisible_levels h
  have p := uniform_isogeny_index_bound_of_components (effective_bound_of_theta_height_data (fourfold_field_bound_of_transfer effective_eightfold_lattice_transfer) hM hC h level)
    generatedBySmallTrace_of_finite idempotent_bounded
  ⟨computable_period_presentations_of_bounds p (effective_bound_of_period_transfer effective_fixed_period_transfer hM hC h),
    finitely_many_period_lattices p (chart_counting_of_fixed_transfer effective_fixed_period_transfer hM hC h level)⟩

end PeriodLatticeRealization
