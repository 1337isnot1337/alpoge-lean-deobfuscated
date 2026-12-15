/- Reading edition
Combines chart, value, representation and field extension inputs to show that the
pointwise pairing of smooth sections is continuous and satisfies two sided measure and
density bounds.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.C.CompactUniformBounds

noncomputable section
open Filter Topology Complex MeasureTheory
namespace ProjectiveVarieties2.OperatorModel

theorem pairing_bounds_of_inputs : BaseLaws2 → HolomorphicChartLaws → BundleChartLaws → endomorphismFieldRepresentation → PointwiseNormLaws := by
  intro l d1 d2 d3 n V _ _ _ G Z
  obtain ⟨c1, -, hChartSpec, hChartCover, -⟩ := d1 n Z
  obtain ⟨-, t2, hSumTripleZero, hTransfer, -⟩ := d3 n V G Z
  obtain ⟨g1, g2, -, -, hRepQ, -⟩ := l.G2 n V G
  have sσ := hTransfer (fun x => G.σ (Z.g x)) (by simp)
  have gp := fun x => (l.hGNonneg8 n).2.1 _ (Z.pos x)
  have hDetNeZero : ∀ x, (Z.g x).det ≠ 0 := fun x z => (gp x).1.ne' (by rw [z, zero_re])
  have hQRep : ∀ (u v : Z.M → V) (c : ComplexChart n Z.M) y, G.q (G.rep u c y) (G.rep v c y) = ((toP c y).det : ℝ) * G.q (u (c.symm y)) (v (c.symm y)) := fun u v c y => hRepQ _ _ _
  have hDetCont : ∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ y ∈ c.target, ContinuousAt (fun z => (toP c z).det * (Z.g (c.symm z)).det.re) y := fun c s y m => by
    obtain ⟨c', h, m', -⟩ := sσ (c.symm y)
    have a := (hChartCover c c' s (c1 c' h).1 _ ⟨c.map_target m, m'⟩).1
    rw [c.right_inv m] at a
    have b : ContinuousAt (chartMetric Z.g c') (c' (c.symm y)) :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ((hSumTripleZero c' h _ (c'.map_source m')).2.1 j k).continuousAt
    have hJacDetCont : ContinuousAt (fun z => (translateWitt c c' z).det) y := ContinuousLinearMap.continuous_det.continuousAt.comp (a.continuousAt_fderiv (by simp))
    have hMetricDetCont : ContinuousAt (fun z => (chartMetric Z.g c' (c' (c.symm z))).det.re) y :=
      (continuous_re.comp continuous_id.matrix_det).continuousAt.comp (ContinuousAt.comp (f := c' ∘ c.symm) b a.continuousAt)
    refine (hJacDetCont.mul hMetricDetCont).congr ?_
    filter_upwards [c.open_target.mem_nhds m, (c.continuousAt_symm m).eventually (c'.open_source.mem_nhds m')] with z hMemTarget3 hMemSource2
    have e := (hChartCover c c' s (c1 c' h).1 _ ⟨c.map_target hMemTarget3, hMemSource2⟩).2.2.1
    rw [c.right_inv hMemTarget3] at e
    have e' : (toP c z).det = (toP c' (c' (c.symm z))).det * (translateWitt c c' z).det := by
      rw [e]
      exact LinearMap.det_comp _ _
    show (translateWitt c c' z).det * (pull _ _).det.re = _
    rw [(((l.hGNonneg8 n).1 _ ((c1 c' h).2 _ (c'.map_source hMemSource2)).1).2.2.2.2.2 _).2.2.1, c'.left_inv hMemSource2, re_ofReal_mul, e']
    ring
  refine ⟨fun u v hUProp hVProp => ?_, fun c K s k sub => ?_⟩
  · have cF : Continuous fun x => G.q (u x) (v x) / (Z.g x).det := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, h, m, -⟩ := hUProp x
      have s := (c1 c h).1
      have m' := c.map_source m
      have a : ContinuousAt (fun y => G.q (G.rep u c y) (G.rep v c y) / (((toP c y).det * (Z.g (c.symm y)).det.re : ℝ) : ℂ)) (c x) :=
        ((G.q.continuous.continuousAt.comp (((d2 n V G Z).2.2.1 u hUProp).2 c s _ m').1.continuousAt).clm_apply (((d2 n V G Z).2.2.1 v hVProp).2 c s _ m').1.continuousAt).div
          (continuous_ofReal.continuousAt.comp (hDetCont c s _ m')) (ofReal_ne_zero.2 (mul_pos (hChartSpec c s _ m').2.2 (gp _).1).ne')
      refine (a.comp (c.continuousAt m)).congr ?_
      filter_upwards [c.open_source.mem_nhds m] with z hMemTarget3
      rw [Function.comp_apply, hQRep, c.left_inv hMemTarget3, ofReal_mul, ← (gp z).2.1, mul_div_mul_left _ _ (ofReal_ne_zero.2 (hChartSpec c s _ (c.map_source hMemTarget3)).2.2.ne')]
    refine ⟨cF, fun μ hμ c s A a m => (hμ.2.2 c s _ cF A a m).trans (congrArg _ (funext fun y => ?_))⟩
    rw [hQRep, mul_assoc, mul_div_cancel₀ _ (hDetNeZero _)]
  have e : ∀ y ∈ K, ∀ u : Z.M → V, (G.q (G.rep u c y) (G.chartOperator (fun x => G.σ (Z.g x)) c y (G.rep u c y))).re =
      (toP c y).det * (G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))).re := fun y m u => by
    rw [← ((t2 c s y (sub m)).1 _).2.1 u, hQRep, re_ofReal_mul]
  obtain ⟨C, C0, h⟩ := CompactUniformBounds.exists_uniform_norm_equiv_on_compact G.q k (S := G.chartOperator (fun x => G.σ (Z.g x)) c) (fun y m => (((t2 c s y (sub m)).1 _).1 sσ).continuousAt.continuousWithinAt)
    (fun y m => (hDetCont c s y (sub m)).continuousWithinAt) (fun y m => mul_pos (hChartSpec c s y (sub m)).2.2 (gp _).1) fun y m r hRMem => by
      have a : G.rep (fun _ : Z.M => G.Γ (fromChartDeriv c y) r) c y = r := by
        show (G.Γ (toP c y) * G.Γ (fromChartDeriv c y)) r = r
        rw [← g2, (hChartSpec c s y (sub m)).2.1, g1]
        rfl
      have b := e y m fun _ => G.Γ (fromChartDeriv c y) r
      rw [a] at b
      rw [b]
      exact mul_pos (hChartSpec c s y (sub m)).2.2 ((l.hodgeSign n V G _ (Z.pos _)).2.2.1 _ fun z => hRMem (a.symm.trans ((congrArg (G.Γ (toP c y)) z).trans (map_zero _))))
  refine ⟨C, C0, fun y m => ⟨fun u => ?_, (h y m).2⟩⟩
  have := (h y m).1 (G.rep u c y)
  rw [e y m, mul_div_mul_left _ _ (hChartSpec c s y (sub m)).2.2.ne', ← div_ofReal_re, ← (gp _).2.1] at this
  exact this

end ProjectiveVarieties2.OperatorModel
