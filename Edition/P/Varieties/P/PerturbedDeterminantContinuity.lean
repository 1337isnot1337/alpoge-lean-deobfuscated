/- Reading edition
Shows pullbacks and chart metrics are linear in the metric and determinant ratios are
chart independent, proving continuity of perturbed determinant ratios.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel
namespace PerturbedDeterminantContinuity
variable {n : ℕ}

theorem pull_add_smul (A : E n →L[ℝ] E n) (g g' : SquareMatrix n) (a : ℂ) : pull A (g + a • g') = pull A g + a • pull A g' := by
  simp only [pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem chartMetric_add_smul {Z : KahlerManifold n} (g g' : Z.M → SquareMatrix n) (a : ℂ) (c : ComplexChart n Z.M) (y : E n) :
    chartMetric (fun x => g x + a • g' x) c y = chartMetric g c y + a • chartMetric g' c y := pull_add_smul _ _ _ _

theorem det_ratio_chartMetric (C : ChartAnalysisLaws) {Z : KahlerManifold n} (g g' : Z.M → SquareMatrix n) {c : ComplexChart n Z.M} (hc : IsHolomorphicChart c) {x : Z.M} (hx : x ∈ c.source) :
    (chartMetric g c (c x)).det.re / (chartMetric g' c (c x)).det.re = (g x).det.re / (g' x).det.re := by
  obtain ⟨-, -, -, -, -, hLast⟩ := (C.hGNonneg8 n).1 _ (((C.D1 n Z).1 c hc).2 _ (c.map_source hx)).1
  have pos : 0 < (toP c (c x)).det := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source hx)).2.2
  rw [chartMetric, chartMetric, c.left_inv hx, (hLast _).2.2.1, (hLast _).2.2.1, re_ofReal_mul, re_ofReal_mul, mul_div_mul_left _ _ pos.ne']

end PerturbedDeterminantContinuity

theorem perturbed_determinant_continuous : ChartAnalysisLaws → PerturbedDeterminantContinuous := fun C n Z γ h => by
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨c, hc, hx, hγ⟩ := h q.2
  obtain ⟨m, ⟨G⟩⟩ := C.hOneLe11 n
  obtain ⟨p, s, -⟩ := (C.auxInput10 n _ G Z).2.2.1 c hc _ (c.map_source hx)
  have h1 : ContinuousAt (chartMetric Z.g c) (c q.2) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × Z.M => c q.2) q :=
    ContinuousAt.comp (g := c) (c.continuousAt hx) continuous_snd.continuousAt
  have h0 : Continuous fun g : SquareMatrix n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun q : ℝ × Z.M => chartMetric Z.g c (c q.2)) q :=
    ContinuousAt.comp (g := chartMetric Z.g c) (f := fun q : ℝ × Z.M => c q.2) h1 h2
  have h4 : ContinuousAt (fun q : ℝ × Z.M => chartMetric γ c (c q.2)) q :=
    ContinuousAt.comp (g := chartMetric γ c) (f := fun q : ℝ × Z.M => c q.2) hγ h2
  have h5 : ContinuousAt (fun q : ℝ × Z.M => ((q.1 : ℝ) : ℂ)) q := (continuous_ofReal.comp continuous_fst).continuousAt
  have hContAt : ContinuousAt (fun q : ℝ × Z.M => (chartMetric γ c (c q.2) + (q.1 : ℂ) • chartMetric Z.g c (c q.2)).det.re /
      (chartMetric Z.g c (c q.2)).det.re) q :=
    (h0.continuousAt.comp (h4.add (h5.smul h3))).div (h0.continuousAt.comp h3) ((C.hGNonneg8 n).2.1 _ p).1.ne'
  refine hContAt.congr ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)] with u hu
  rw [← PerturbedDeterminantContinuity.chartMetric_add_smul]
  exact PerturbedDeterminantContinuity.det_ratio_chartMetric C _ _ hc hu

end ProjectiveVarieties2.OperatorModel
