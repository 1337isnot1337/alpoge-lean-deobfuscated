/- Reading edition
Shows from the analytic inputs, using projective image bounds, that every valid datum
satisfies the mass estimate for its approximate closure data.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.C.CoordinateReorderingCharts

open MvPolynomial MeasureTheory Filter Topology

namespace ProjectiveVarieties2.OperatorModel
open approxValid

theorem valid_data_mass_bound : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.mass2 J D.ϑ := fun o σ J J' _ _ D ok p U G G' P hP ne => by
  obtain ⟨Q, β, A, h1, h2⟩ := o.chartVolume σ J J' p U G G' P hP ne
  refine ⟨fun i => swapReindexCLM p finProdFinEquiv ⁻¹' A i, fun i => Q i ∘ swapReindexCLM p finProdFinEquiv, β,
    fun i => ⟨(swapReindexCLM p finProdFinEquiv).continuous.measurable (h1 i).1, fun z hz => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, ⟨Ω, D, O, l, L, g, s, s'⟩, h⟩ := h1 i
    refine ⟨s (s' hz).2, (g.hAnalytic2 _ (s' hz)).comp ((swapReindexCLM p finProdFinEquiv).analyticAt z), (h _ hz).1, ?_, fun i' z' hz' t e e' => ?_⟩
    · filter_upwards [(swapReindexCLM p finProdFinEquiv).continuous.continuousAt.preimage_mem_nhds ((g.opens.2.1.prod g.opens.2.2).mem_nhds (s' hz))] with q hq
      exact (g.mem _ hq.1 _ hq.2).1.1
    · exact ((h _ hz).2 i' _ hz' t e e').imp_right fun a => reorderEmbed_injective _ a
  obtain ⟨pj, -, hProj12⟩ := ok (G' y) (o.holomorphicCharts _ _ _ _ _ _ J' U G' hP.top y hy)
  obtain ⟨hProj12, -⟩ := hProj12 (G y) (P y) (hP.patch y hy)
  have hSectionMeas : ∀ i, MeasurableSet {w | (w, y) ∈ A i} := fun i => measurable_prodMk_right (h1 i).1
  rw [(o.normSquaredIntegral σ J J' D ok p U G G' P hP y hy).2]
  refine ((o.CanonicalVolumeDensity _ _ D.𝒢 _ (D.K (G' y)) _ hProj12.1).2 (fun i => {x | ∃ w ∈ {w | (w, y) ∈ A i}, D.ε (G' y) x = projectorMatrix (Q i (w, y))}) (fun i => {w | (w, y) ∈ A i})
    (fun i w => (P y).liftValue (RingHom.id ℂ) (β i) (Q i (w, y)) (pairPartialDeriv (fun w => Q i (w, y)) w)) (fun x => ?_) fun i => ⟨hSectionMeas i, fun ⟨x, w, hw, _⟩ => ?_⟩).trans
    (le_of_eq (tsum_congr fun i => ?_))
  · obtain ⟨z, hz, e⟩ : D.ε (G' y) x ∈ projectorMatrix '' vanishingLocus2 (G' y) := pj.lines.2 ▸ Set.mem_range_self x
    obtain ⟨i, w, a, m, rfl⟩ := h2 y hy z hz
    exact ⟨i, w, m, e.symm.trans ((o.ConeTangentCriterion _ _ (G' y) _).2.2.1 a (left_ne_zero_of_smul hz.1))⟩
  · obtain ⟨-, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    obtain ⟨c, c1, c2, hcSpec⟩ := exists_holomorphic_chart_of_graph_projection o.commutatorTerm g pj (B := {w | (w, y) ∈ A i}) (fun w hw => s' hw) ⟨w, hw⟩
    refine ⟨c, c1, c2, fun x hx => ?_⟩
    have hx := c2.le hx
    have t := hProj12.2 c (fun w => Q i (w, y)) x (β i) c1 (hcSpec x hx.1) (h (c x, y) hx.2).1
    exact t
  · obtain ⟨m, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    rw [lintegral_reindex finProdFinEquiv]
    refine setLIntegral_congr_fun (measurable_prodMk_left ((swapReindexCLM p finProdFinEquiv).continuous.measurable m)) fun z hz => ?_
    have e := funext (fderiv_reorder_single finProdFinEquiv (Q i) y z (g.hAnalytic2 _ (s' hz)).differentiableAt)
    exact congrArg (fun w => ‖(P y).liftValue (RingHom.id ℂ) (β i) (Q i (z ∘ finProdFinEquiv.symm, y)) w‖ₑ ^ 2) e.symm

end ProjectiveVarieties2.OperatorModel
