/- Reading edition
Combines field extension height inputs, chart localization and endomorphism field
representations to construct a volume measure on each compact complex manifold model.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.C.ChartDensityVolumeMeasure

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel

theorem volume_measure_exists_of_inputs : BaseLaws2 → HolomorphicChartLaws → endomorphismFieldRepresentation → volumeMeasureExists := by
  intro L ch hAux n Z
  obtain ⟨m, ⟨G⟩⟩ := L.hOneLe11 n
  obtain ⟨c1, -, hc1Bound, hc1Spec, -⟩ := ch n Z
  have := heightTransfer.volume_isAddHaarMeasure n
  have g := fun x => (L.hGNonneg8 n).2.1 _ (Z.pos x)
  obtain ⟨μ, a, b, h⟩ := heightTransfer.exists_measure_of_chart_densities volume (IsOrientedSmoothChart (n := n) (M := Z.M)) (fun c y => (toP c y).det * (Z.g (c.symm y)).det.re)
    (fun c s y p => mul_pos (hc1Bound c s y p).2.2 (g _).1) (fun x => ⟨_, (c1 _ (Z.holomorphic x)).1, mem_chart_source _ x, by
      refine (heightTransfer.detReContinuousAt fun j k => (((hAux n _ G Z).2.2.1 _ (Z.holomorphic x) _ (mem_chart_target _ x)).2.1 j k).continuousAt).congr ?_
      filter_upwards [chart_target_mem_nhds (E n) x] with y p
      rw [chartMetric, (((L.hGNonneg8 n).1 _ ((c1 _ (Z.holomorphic x)).2 y p).1).2.2.2.2.2 _).2.2.1, Complex.re_ofReal_mul]⟩)
    fun c c' s s' x p => by
      obtain ⟨d, e, f, -⟩ := hc1Spec c c' s s' x p
      refine ⟨d.of_le (by exact_mod_cast le_top), ?_⟩
      change (toP c (c x)).det * (Z.g (c.symm (c x))).det.re = |(translateWitt c c' (c x)).det| * ((toP c' (c' x)).det * (Z.g (c'.symm (c' x))).det.re)
      rw [f, heightTransfer.det_comp_clm, c.left_inv p.1, c'.left_inv p.2, abs_of_pos e]
      ring
  refine ⟨μ, a, b, fun c s F hF A p q => (h c s F hF A p q).trans (congrArg _ (funext fun y => ?_))⟩
  rw [Complex.ofReal_mul, ← (g _).2.1]

end ProjectiveVarieties2.OperatorModel
