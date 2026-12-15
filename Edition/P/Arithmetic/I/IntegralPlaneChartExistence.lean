/- Reading edition
Constructs an integral plane curve chart with integral defining and denominator
polynomials at a branch on an irreducible component, assuming the parameter has simple
valuation at matching nodal branches.
-/

import P.Arithmetic.L.LocalPlaneChartModelConstruction

namespace ArithmeticCore.Pipeline
open PlaneChartConstruction

theorem exists_integral_plane_chart (h : HypPrimitiveModel) : MonicGeneratingModelAtPlace := by
  intro K L _ _ _ _ _ _ W hW f m Q ν b hb hr hN
  have := residue_field_hypotheses_of_rat_mem L h hW
  obtain ⟨z, a, G, p, c⟩ := exists_local_plane_chart_data ν hb hr hN
  exact ⟨⟨f, z, G, p, none⟩, rfl, ⟨c.mem, c.integral_closure_le_gen_inv, fun _ e => mem_valuation_subring_of_mem_local_ring ν.tr (branch_ring_above b) (c.chart_ring_le_local_ring ν.tr e)⟩,
    c.eqn.monic, c.eqn.degree, (c.eqn.ker G).2 dvd_rfl, c.eqn.top,
    fun i j => ⟨mem_coeffRing_iff.1 c.eqn.mem i j, mem_coeffRing_iff.1 c.hmem i j⟩, c.aeval_aeval_denominator_ne_zero⟩

end ArithmeticCore.Pipeline
