/- Reading edition
Shows that a nonempty parameterized polynomial graph configuration yields an open
coordinate region with a continuous inverse map, giving compatible charts built from
valuation-based height ratios and a norm function.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
import P.Varieties.P.ProjectorEmbeddingCharts

noncomputable section
open Filter Topology

namespace ProjectiveVarieties2.OperatorModel

theorem graph_gives_charts_holds : graphGivesCharts := by
  intro n N k d J G Ω D O l L P g ne
  refine ⟨_, commutatorTerm.isOpen_nonvanishing_inter_preimage l g.opens.1, fun q => L (commutatorTerm.norm2 l q), L.continuous.comp_continuousOn ((commutatorTerm.continuousOn_normalizedColumn l).mono Set.inter_subset_left),
    fun t m h M _ ε e => ?_⟩
  have hAnalytic2 : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, t)) y := fun y q =>
    AnalyticAt.comp (g := P) (f := fun y => (y, t)) (g.hAnalytic2 (y, t) ⟨q, m⟩) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c, c1, c2, hcFinite, hcSpec⟩ := commutatorTerm.exists_projective_chart (pj := projectorMatrix) (fun _ _ _ => rfl) l (C := vanishingLocus2 (G t)) (p := fun y => P (y, t)) g.opens.1 g.opens.2.1 ne L
    (fun y q => (hAnalytic2 y q).continuousAt.continuousWithinAt) (fun z q => ⟨q.1, fun a a0 => ⟨smul_ne_zero a0 q.1, fun j => commutatorTerm.hom (h j) a (q.2 j)⟩⟩)
    (fun y q => ⟨(g.mem y q t m).1, (g.mem y q t m).2.1, (g.mem y q t m).2.2.1⟩) (g.hLeftInverse5 t m) e.1 e.2
  refine ⟨c, c1, c2, fun x q => ?_⟩
  have r : c x ∈ D := c1 ▸ c.map_source q
  refine ⟨hcFinite x, ((hcSpec _ r).trans (congrArg ε (c.left_inv q))).symm, q, ?_⟩
  filter_upwards [g.opens.2.1.mem_nhds r] with y s
  refine ⟨⟨hAnalytic2 y s, commutatorTerm.injective_tangent_affine l L (hAnalytic2 y s) ?_⟩, (g.mem y s t m).1.1, hcSpec y s, (g.mem y s t m).2.2.2⟩
  filter_upwards [g.opens.2.1.mem_nhds s] with z u
  exact ⟨(g.mem z u t m).2.1, (g.mem z u t m).2.2.1⟩

end ProjectiveVarieties2.OperatorModel
