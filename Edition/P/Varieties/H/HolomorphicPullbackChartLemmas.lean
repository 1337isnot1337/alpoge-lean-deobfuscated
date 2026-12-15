/- Reading edition
Develops chart-level lemmas for a holomorphic map between complex manifolds, showing chart
transitions, local derivatives and twisted determinant blocks are holomorphic, and
combines them into the pullback form properties.
-/

import P.Varieties.P.PullbackFormDefinitions
import P.Varieties.A.AntilinearPartSmoothness
import P.Varieties.H.HolomorphicChartDerivatives
import P.Varieties.O.OrientedChartTransitions

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace ChartTransfer
variable {n : ℕ} {Z X : KahlerManifold n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c d : ComplexChart n Z.M} {c' d' : ComplexChart n X.M} {z : Z.M}

theorem hat {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} {y : E n} (h : IsHolomorphicNear f y) :
    DifferentiableAt ℂ f y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ f t) h

theorem locally_holomorphic_of_chart_eventually {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E n → W} (hc : z ∈ c.source)
    (h : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ f (c x)) : IsHolomorphicNear f (c z) :=
  (c.eventually_nhds (fun y => DifferentiableAt ℂ f y) hc).2 h

theorem eventuallyEq_of_chart_eventually {W : Type} {f g : E n → W} (hc : z ∈ c.source) (h : ∀ᶠ x in 𝓝 z, f (c x) = g (c x)) : f =ᶠ[𝓝 (c z)] g :=
  (c.eventually_nhds (fun y => f y = g y) hc).2 h

theorem chartLocalRep_apply_chart (h : z ∈ c.source) : chartLocalRep ψ c c' (c z) = c' (ψ z) := congrArg (fun x => c' (ψ x)) (c.left_inv h)

theorem eventually_pair (hψ : Continuous ψ) (h : Pair ψ c c' z) : ∀ᶠ x in 𝓝 z, Pair ψ c c' x := by
  filter_upwards [c.open_source.mem_nhds h.2.2.1,
    hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds h.2.2.2)] with x h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

theorem chartAt_pair (ψ : Z.M → X.M) (z : Z.M) : Pair ψ (chartAt (E n) z) (chartAt (E n) (ψ z)) z :=
  ⟨Z.holomorphic z, X.holomorphic _, mem_chart_source _ _, mem_chart_source _ _⟩

theorem chartLocalRep_eventuallyEq_source_change (hc : z ∈ c.source) (hd : z ∈ d.source) : chartLocalRep ψ c c' =ᶠ[𝓝 (c z)] chartLocalRep ψ d c' ∘ (d ∘ c.symm) := by
  refine eventuallyEq_of_chart_eventually hc ?_
  filter_upwards [c.open_source.mem_nhds hc, d.open_source.mem_nhds hd] with x h1 h2
  show c' (ψ (c.symm (c x))) = c' (ψ (d.symm (d (c.symm (c x)))))
  rw [c.left_inv h1, d.left_inv h2]

theorem chartLocalRep_eventuallyEq_target_change (hψ : Continuous ψ) (hc : z ∈ c.source) (hd : ψ z ∈ c'.source) :
    chartLocalRep ψ c d' =ᶠ[𝓝 (c z)] (d' ∘ c'.symm) ∘ chartLocalRep ψ c c' := by
  refine eventuallyEq_of_chart_eventually hc ?_
  filter_upwards [c.open_source.mem_nhds hc, hψ.continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hd)] with x h1 h2
  have h3 : ψ x ∈ c'.source := h2
  show d' (ψ (c.symm (c x))) = d' (c'.symm (c' (ψ (c.symm (c x)))))
  rw [c.left_inv h1, c'.left_inv h3]

theorem toP_complex_linear (C : ChartAnalysisLaws) (hc : IsHolomorphicChart c) (h : z ∈ c.source) : isComplexLinear (toP c (c z)) :=
  (((C.D1 n Z).1 c hc).2 _ (c.map_source h)).1

theorem comp_chartTransition_eq (C : ChartAnalysisLaws) (hc : IsHolomorphicChart c) (hd : IsHolomorphicChart d) (h1 : z ∈ c.source) (h2 : z ∈ d.source) :
    DifferentiableAt ℂ (d ∘ c.symm) (c z) ∧
      (toMatrix5 (toP c (c z))).det = (toMatrix5 (toP d (d z))).det * (toMatrix5 (translateWitt c d (c z))).det := by
  obtain ⟨a1, -, -, hPairProp, -⟩ := C.D1 n Z
  obtain ⟨-, -, hIndexCard, -, -, hTagBound⟩ := hPairProp c d (a1 c hc).1 (a1 d hd).1 z ⟨h1, h2⟩
  refine ⟨(hTagBound hc hd).1, ?_⟩
  rw [hIndexCard, ((C.hGNonneg8 n).1 _ (toP_complex_linear C hd h2)).2.2.1, Matrix.det_mul]

theorem regular_of_holomorphic_transition (C : ChartAnalysisLaws) {f : E n → E n} {y : E n} (h : IsHolomorphicNear f y) :
    DifferentiableAt ℂ (fun y => (toMatrix5 (fderiv ℝ f y)).det) y := by
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (show ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t from h)
  exact HolomorphicChartDerivatives.differentiableAt_jacobian_det ((C.hEstimate14 _ _ f O h2 fun t ht => (h1 t ht).differentiableWithinAt).contDiffAt (h2.mem_nhds h3))

theorem differentiableAt_transition_comp (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (chartLocalRep ψ c c') (c z) := by
  obtain ⟨d, d', p, hd, -⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (chartLocalRep ψ d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 : DifferentiableAt ℂ (chartLocalRep ψ c d') (c z) :=
    (hd'.comp (c z) (comp_chartTransition_eq C h.1 p.1 h.2.2.1 p.2.2.1).1).congr_of_eventuallyEq (chartLocalRep_eventuallyEq_source_change h.2.2.1 p.2.2.1)
  have h2 : DifferentiableAt ℂ (c' ∘ d'.symm) (chartLocalRep ψ c d' (c z)) := by
    rw [chartLocalRep_apply_chart h.2.2.1]; exact (comp_chartTransition_eq C p.2.1 h.2.1 p.2.2.2 h.2.2.2).1
  exact (h2.comp (c z) h1).congr_of_eventuallyEq (chartLocalRep_eventuallyEq_target_change hψ.1 h.2.2.1 p.2.2.2)

theorem holomorphic (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) : IsHolomorphicNear (chartLocalRep ψ c c') (c z) :=
  locally_holomorphic_of_chart_eventually h.2.2.1 ((eventually_pair hψ.1 h).mono fun _ q => differentiableAt_transition_comp C hψ q)

theorem local_derivative_complex_linear (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (z : Z.M) : isComplexLinear (chartDerivAt ψ z) := fun v => OrientedChartTransitions.complex_linear (differentiableAt_transition_comp C hψ (chartAt_pair ψ z)) v

theorem fderiv_chartLocalRep_change (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) (p : Pair ψ d d' z) :
    fderiv ℝ (chartLocalRep ψ d d') (d z) ∘L translateWitt c d (c z) = translateWitt c' d' (c' (ψ z)) ∘L fderiv ℝ (chartLocalRep ψ c c') (c z) := by
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have h1 : HasFDerivAt (chartLocalRep ψ d d') (fderiv ℝ (chartLocalRep ψ d d') (d z)) ((d ∘ c.symm) (c z)) := by
    rw [e1]; exact ((differentiableAt_transition_comp C hψ p).restrictScalars ℝ).hasFDerivAt
  have h0 : HasFDerivAt (d ∘ c.symm) (translateWitt c d (c z)) (c z) :=
    ((comp_chartTransition_eq C h.1 p.1 h.2.2.1 p.2.2.1).1.restrictScalars ℝ).hasFDerivAt
  have h2 := (h1.comp (c z) h0).congr_of_eventuallyEq (chartLocalRep_eventuallyEq_source_change h.2.2.1 p.2.2.1)
  have h3 : HasFDerivAt (d' ∘ c'.symm) (translateWitt c' d' (c' (ψ z))) (chartLocalRep ψ c c' (c z)) := by
    rw [chartLocalRep_apply_chart h.2.2.1]; exact ((comp_chartTransition_eq C h.2.1 p.2.1 h.2.2.2 p.2.2.2).1.restrictScalars ℝ).hasFDerivAt
  have h5 : HasFDerivAt (chartLocalRep ψ c c') (fderiv ℝ (chartLocalRep ψ c c') (c z)) (c z) := ((differentiableAt_transition_comp C hψ h).restrictScalars ℝ).hasFDerivAt
  have h4 := (h3.comp (c z) h5).congr_of_eventuallyEq (chartLocalRep_eventuallyEq_target_change hψ.1 h.2.2.1 h.2.2.2)
  exact h2.unique h4

theorem toP_eq_transition_to_chartAt (h : z ∈ c.source) : toP c (c z) = translateWitt c (chartAt (E n) z) (c z) := by
  unfold toP
  rw [c.left_inv h]

theorem transport_formula (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) :
    chartDerivAt ψ z ∘L toP c (c z) = toP c' (c' (ψ z)) ∘L fderiv ℝ (chartLocalRep ψ c c') (c z) := by
  rw [toP_eq_transition_to_chartAt h.2.2.1, toP_eq_transition_to_chartAt h.2.2.2]
  exact fderiv_chartLocalRep_change C hψ h (chartAt_pair ψ z)

def jacobianWeightedDensity (ψ : Z.M → X.M) (F : Z.M → ℂ) (c : ComplexChart n Z.M) (c' : ComplexChart n X.M) (y : E n) : ℂ :=
  (toMatrix5 (toP c' (chartLocalRep ψ c c' y))).det * F (c.symm y)

theorem twisted_block_at_chart_point (h : z ∈ c.source) : jacobianWeightedDensity ψ F c c' (c z) = (toMatrix5 (toP c' (c' (ψ z)))).det * F z := by
  unfold jacobianWeightedDensity
  rw [chartLocalRep_apply_chart h, c.left_inv h]

theorem twisted_block_differentiable (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) : DifferentiableAt ℂ (jacobianWeightedDensity ψ F c c') (c z) := by
  obtain ⟨d, d', p, -, hd⟩ := hψ.2 z
  have e1 : (d ∘ c.symm) (c z) = d z := congrArg d (c.left_inv h.2.2.1)
  have hd' : DifferentiableAt ℂ (jacobianWeightedDensity ψ F d d') ((d ∘ c.symm) (c z)) := by rw [e1]; exact hat hd
  have h1 := hd'.comp (c z) (comp_chartTransition_eq C h.1 p.1 h.2.2.1 p.2.2.1).1
  have h2 : IsHolomorphicNear (d' ∘ c'.symm) (c' (ψ z)) := locally_holomorphic_of_chart_eventually h.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds h.2.2.2, d'.open_source.mem_nhds p.2.2.2] with x h3 h4
    exact (comp_chartTransition_eq C h.2.1 p.2.1 h3 h4).1)
  have h3 : DifferentiableAt ℂ (fun y => (toMatrix5 (fderiv ℝ (d' ∘ c'.symm) y)).det) (chartLocalRep ψ c c' (c z)) := by
    rw [chartLocalRep_apply_chart h.2.2.1]; exact regular_of_holomorphic_transition C h2
  refine (h1.mul (h3.comp (c z) (differentiableAt_transition_comp C hψ h))).congr_of_eventuallyEq (eventuallyEq_of_chart_eventually h.2.2.1 ?_)
  filter_upwards [eventually_pair hψ.1 h, eventually_pair hψ.1 p] with x q r
  show jacobianWeightedDensity ψ F c c' (c x) = jacobianWeightedDensity ψ F d d' (d (c.symm (c x))) * (toMatrix5 (translateWitt c' d' (chartLocalRep ψ c c' (c x)))).det
  rw [c.left_inv q.2.2.1, twisted_block_at_chart_point q.2.2.1, twisted_block_at_chart_point r.2.2.1, chartLocalRep_apply_chart q.2.2.1, (comp_chartTransition_eq C q.2.1 r.2.1 q.2.2.2 r.2.2.2).2]
  ring

theorem det_pullback_transform_identity (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) : (toMatrix5 (toP c (c z))).det * (F z * (toMatrix5 (chartDerivAt ψ z)).det) =
    jacobianWeightedDensity ψ F c c' (c z) * (toMatrix5 (fderiv ℝ (chartLocalRep ψ c c') (c z))).det := by
  have k : (toMatrix5 (chartDerivAt ψ z ∘L toP c (c z))).det = (toMatrix5 (toP c' (c' (ψ z)) ∘L fderiv ℝ (chartLocalRep ψ c c') (c z))).det := by
    rw [transport_formula C hψ h]
  rw [((C.hGNonneg8 n).1 _ (local_derivative_complex_linear C hψ z)).2.2.1, ((C.hGNonneg8 n).1 _ (toP_complex_linear C h.2.1 h.2.2.2)).2.2.1, Matrix.det_mul,
    Matrix.det_mul] at k
  rw [twisted_block_at_chart_point h.2.2.1]
  linear_combination F z * k

theorem top (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) :
    IsHolomorphicNear (chartDensity (fun z => F z * (toMatrix5 (chartDerivAt ψ z)).det) c) (c z) := by
  refine locally_holomorphic_of_chart_eventually h.2.2.1 ((eventually_pair hψ.1 h).mono fun x q => ?_)
  refine ((twisted_block_differentiable C hψ q).mul (regular_of_holomorphic_transition C (holomorphic C hψ q))).congr_of_eventuallyEq (eventuallyEq_of_chart_eventually q.2.2.1 ((eventually_pair hψ.1 q).mono fun x' r => ?_))
  show (toMatrix5 (toP c (c x'))).det * (F (c.symm (c x')) * (toMatrix5 (chartDerivAt ψ (c.symm (c x')))).det) =
    jacobianWeightedDensity ψ F c c' (c x') * (toMatrix5 (fderiv ℝ (chartLocalRep ψ c c') (c x'))).det
  rw [c.left_inv r.2.2.1]
  exact det_pullback_transform_identity C hψ r

theorem matrix_of_id_eq_one : toMatrix5 (ContinuousLinearMap.id ℝ (E n)) = 1 := by
  ext i j
  simp [toMatrix5, Matrix.one_apply, Pi.single_apply]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem contDiffAt_apply {T : E n → V →L[ℂ] V} {y : E n} (u : V) (h : ContDiffAt ℝ ∞ T y) : ContDiffAt ℝ ∞ (fun y => T y u) y :=
  ((ContinuousLinearMap.apply ℂ V u).contDiff.restrict_scalars ℝ).contDiffAt.comp y h

variable [FiniteDimensional ℂ V]

theorem continuousAt_norm_sq_div_det (C : ChartAnalysisLaws) (G : FormFiberModel n V) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) :
    ContinuousAt (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) z := by
  obtain ⟨p, s, -⟩ := (C.auxInput10 n V G X).2.2.1 c' h.2.1 _ (c'.map_source h.2.2.2)
  have h1 : ContinuousAt (chartMetric X.g c') (c' (ψ z)) :=
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (s j k).continuousAt
  have h2 : ContinuousAt (fun x => c' (ψ x)) z :=
    ContinuousAt.comp (g := c') (c'.continuousAt h.2.2.2) hψ.1.continuousAt
  have h0 : Continuous fun g : SquareMatrix n => g.det.re := Complex.continuous_re.comp continuous_id.matrix_det
  have h3 : ContinuousAt (fun x => (chartMetric X.g c' (c' (ψ x))).det.re) z :=
    h0.continuousAt.comp (ContinuousAt.comp (g := chartMetric X.g c') (f := fun x => c' (ψ x)) h1 h2)
  have h4 : ContinuousAt (fun x => jacobianWeightedDensity ψ F c c' (c x)) z :=
    ContinuousAt.comp (g := jacobianWeightedDensity ψ F c c') (twisted_block_differentiable C hψ h).continuousAt (c.continuousAt h.2.2.1)
  have h5 : ContinuousAt (fun x => ‖jacobianWeightedDensity ψ F c c' (c x)‖ ^ 2 / (chartMetric X.g c' (c' (ψ x))).det.re) z :=
    (h4.norm.pow 2).div h3 ((C.hGNonneg8 n).2.1 _ p).1.ne'
  refine h5.congr ?_
  filter_upwards [eventually_pair hψ.1 h] with x q
  obtain ⟨l1, -, -, -, -, hChartProp⟩ := (C.hGNonneg8 n).1 _ (toP_complex_linear C q.2.1 q.2.2.2)
  have pos : 0 < (toP c' (c' (ψ x))).det :=
    ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' q.2.1).1 _ (c'.map_source q.2.2.2)).2.2
  rw [twisted_block_at_chart_point q.2.2.1, chartMetric, c'.left_inv q.2.2.2, (hChartProp _).2.2.1, Complex.re_ofReal_mul, norm_mul, mul_pow, ← l1,
    mul_div_mul_left _ _ pos.ne']

theorem rep (C : ChartAnalysisLaws) (G : FormFiberModel n V) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) (a : Z.M → V →L[ℂ] V) :
    G.rep (G.over ψ F a) c (c z) = ((toMatrix5 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (chartLocalRep ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (fromChartDeriv c' (c' (ψ z)))) G.top) := by
  obtain ⟨-, g2, -, -, -, hGProp⟩ := C.G2 n V G
  have l := ((C.D1 n X).1 c' h.2.1).2 _ (c'.map_source h.2.2.2)
  have i := ((C.D1 n X).2.2.1 c' ((C.D1 n X).1 c' h.2.1).1 _ (c'.map_source h.2.2.2)).1
  have one : (toMatrix5 (toP c' (c' (ψ z)))).det * (toMatrix5 (fromChartDeriv c' (c' (ψ z)))).det = 1 := by
    rw [← Matrix.det_mul, ← ((C.hGNonneg8 n).1 _ l.1).2.2.1, i, matrix_of_id_eq_one, Matrix.det_one]
  have k : G.Γ (toP c (c z)) * G.Γ (chartDerivAt ψ z) = G.Γ (fderiv ℝ (chartLocalRep ψ c c') (c z)) * G.Γ (toP c' (c' (ψ z))) := by
    rw [← g2, ← g2, transport_formula C hψ h]
  have k' : G.Γ (toP c (c z)) (G.Γ (chartDerivAt ψ z) (a z G.top)) =
      G.Γ (fderiv ℝ (chartLocalRep ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z G.top)) :=
    congrArg (fun T : V →L[ℂ] V => T (a z G.top)) k
  show G.Γ (toP c (c z)) (G.over ψ F a (c.symm (c z))) = ((toMatrix5 (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (chartLocalRep ψ c c') (c z)) (G.Γ (toP c' (c' (ψ z))) (a z (G.Γ (fromChartDeriv c' (c' (ψ z))) G.top)))
  have sc : (toMatrix5 (toP c' (c' (ψ z)))).det * F z * (toMatrix5 (fromChartDeriv c' (c' (ψ z)))).det = F z := by
    linear_combination F z * one
  rw [c.left_inv h.2.2.1, FormFiberModel.over, map_smul, k', (hGProp _ l.2).1, map_smul, map_smul, map_smul, smul_smul, sc]

theorem chartOperator_word_smooth_dbar_top_zero (C : ChartAnalysisLaws) (G : FormFiberModel n V) (hc : IsHolomorphicChart c') (l : List (X.M → E n →L[ℝ] E n)) (hl : ∀ ν ∈ l, IsLocallyDbarExact ν) :
    ∀ x ∈ c'.source, ContDiffAt ℝ ∞ (G.chartOperator (G.operatorWordProduct l) c') (c' x) ∧
      G.zerothOrderOp (fun y => G.chartOperator (G.operatorWordProduct l) c' y G.top) (c' x) = 0 := by
  obtain ⟨-, t2, hThetaHalf, -⟩ := C.auxInput10 n V G X
  have hChartSource := ((C.D1 n X).1 c' hc).1
  induction l with
  | nil =>
    intro x hx
    have e : G.chartOperator (G.operatorWordProduct []) c' =ᶠ[𝓝 (c' x)] fun _ => 1 := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx)] with y hy
      exact (t2 c' hChartSource y hy).2.1
    refine ⟨contDiffAt_const.congr_of_eventuallyEq e, (Smooth3.reduce_congr_of_eventuallyEq G (f' := fun _ => G.top)
      (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    simp [FormFiberModel.zerothOrderOp, antiholomorphicPartial]
  | cons ν l ih =>
    intro x hx
    obtain ⟨hMemList, hProp⟩ := ih (fun ν' h => hl ν' (List.mem_cons_of_mem _ h)) x hx
    obtain ⟨c0, hC0Spec, h0⟩ := hl ν (by simp) x
    obtain ⟨W, hW⟩ : ∃ W, IsLocalRepresentative ν c' W x := ⟨_, (C.HolomorphicChartDerivatives n X c0 c' x h0.1 hc h0.2.1 hx).1 ν hC0Spec h0⟩
    have w : ContDiffAt ℝ ∞ W (c' x) := hW.2.2.self_of_nhds.1
    have e0 : G.operatorWordProduct (ν :: l) = (fun x => G.endoAction (ν x)) * G.operatorWordProduct l := funext fun x => by simp [FormFiberModel.operatorWordProduct]
    have e : G.chartOperator (G.operatorWordProduct (ν :: l)) c' =ᶠ[𝓝 (c' x)] fun y => G.endoAction (fderiv ℝ W y) * G.chartOperator (G.operatorWordProduct l) c' y := by
      filter_upwards [c'.open_target.mem_nhds (c'.map_source hx), hW.2.2] with y hy hy'
      rw [e0, ((t2 c' hChartSource y hy).1 _).2.2, ((hThetaHalf c' hc y hy).2.2.2.2.2.2.1 ν).1, (Smooth3.actions_congr_of_antilinearPart_eq G hy'.2).1]
    have s1 : ContDiffAt ℝ ∞ (fun y => G.endoAction (fderiv ℝ W y)) (c' x) := (Smooth3.contDiff_antilinearAction G).contDiffAt.comp _ (Smooth3.fderiv_regular_of_contDiffAt w)
    refine ⟨(s1.mul hMemList).congr_of_eventuallyEq e,
      (Smooth3.reduce_congr_of_eventuallyEq G (f' := fun y => G.endoAction (fderiv ℝ W y) (G.chartOperator (G.operatorWordProduct l) c' y G.top))
        (e.mono fun y hy => congrArg (fun T : V →L[ℂ] V => T G.top) hy)).trans ?_⟩
    exact ((C.delBarIds n V G _ _ (contDiffAt_apply G.top hMemList)).2.2.2.2.2.2.2.2.2.2.2 W w).2.trans (by rw [hProp, map_zero])

end ChartTransfer

theorem pullback_form_properties_holds : ChartAnalysisLaws → PullbackFormProperties := by
  intro C n V _ _ _ G Z X ψ F hψ
  refine ⟨fun z => ⟨_, Z.holomorphic z, mem_chart_source _ z, ChartTransfer.top C hψ (ChartTransfer.chartAt_pair ψ z)⟩, ChartTransfer.local_derivative_complex_linear C hψ,
    continuous_iff_continuousAt.2 fun z => ChartTransfer.continuousAt_norm_sq_div_det C G hψ (ChartTransfer.chartAt_pair ψ z), fun c c' z h => ⟨ChartTransfer.holomorphic C hψ h,
      ChartTransfer.locally_holomorphic_of_chart_eventually h.2.2.1 ((ChartTransfer.eventually_pair hψ.1 h).mono fun x q => ChartTransfer.twisted_block_differentiable C hψ q), ChartTransfer.rep C G hψ h, fun l hl => ?_⟩⟩
  refine (c'.eventually_nhds _ h.2.2.2).2 ?_
  filter_upwards [c'.open_source.mem_nhds h.2.2.2] with x hx
  exact ⟨ChartTransfer.contDiffAt_apply G.top (ChartTransfer.chartOperator_word_smooth_dbar_top_zero C G h.2.1 l hl x hx).1, (ChartTransfer.chartOperator_word_smooth_dbar_top_zero C G h.2.1 l hl x hx).2⟩

end ProjectiveVarieties2.OperatorModel
