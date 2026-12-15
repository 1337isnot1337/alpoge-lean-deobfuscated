/- Reading edition
Shows that a real sequence with pairwise errors bounded by 1/(j+1) beyond M j converges
with the same error bound from each threshold.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentStatements

public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open Filter Topology

theorem exists_limit_of_cauchy_modulus : CauchyModulusLimit := by
  intro u M h
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨M j, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h j n (M j) hn le_rfl) hj
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun j N hN => ?_⟩
  have ht : Tendsto (fun N' => |u N - u N'|) atTop (𝓝 |u N - L|) :=
    (tendsto_const_nhds.sub hL).abs
  exact le_of_tendsto ht (eventually_atTop.2 ⟨M j, fun N' hN' => h j N N' hN hN'⟩)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
