/- Reading edition
Proves the Fubini–Study form is positive semidefinite, shows the pulled back Gram matrix
is invariant under analytic rescaling and coordinate change, and assembles these facts to
construct a pulled back metric.
-/

import P.Varieties.L.LocalAnalyticLiftCompatibility
import P.Varieties.F.FubiniStudyFormAndPullbackMetric
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.PullbackMetricConstruction
open twistOp
variable {n N : ℕ} {p p' : E n → E N} {y : E n}

theorem fubiniStudyForm_self_nonneg {x : E N} (x0 : x ≠ 0) (u : E N) : 0 ≤ fubiniStudyForm x u u := by
  by_cases h : ∀ a : ℂ, a • x + u ≠ 0
  · exact (twistOp.det_pos_of_rightInverse x0 h).le
  · obtain ⟨a, z⟩ := not_forall.1 h
    have e := twistOp.fderiv_transition_inv_comp one_ne_zero x0 u u a a
    rw [one_smul, one_smul, add_comm, not_not.1 z] at e
    rw [← e]
    simp [fubiniStudyForm, pairing2]

theorem posSemidef2 (h : p y ≠ 0) : (pullbackMetricMatrix p y).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => fubiniStudy_conj_symm _ _ _, fun w => ?_⟩
  have := fubiniStudyForm_self_nonneg h (fderiv ℂ p y (star w))
  rwa [transport_formula, star_star] at this

theorem pull_metric_eq {τ : E n → E n} {s : E n → ℂ} {y' : E n} (h : AnalyticAt ℂ p y ∧ p y ≠ 0) (h' : AnalyticAt ℂ p' y') (t : τ y = y')
    (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y) (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) :
    pull (fderiv ℝ τ y) (pullbackMetricMatrix p' y') = pullbackMetricMatrix p y := by
  subst t
  obtain ⟨s0, e0⟩ := e.self_of_nhds
  have d1 := h'.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq (e.mono fun _ a => a.2)))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine Matrix.ext fun j l => ?_
  have := transport_formula p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
  rw [d, d, e0, twistOp.fderiv_transition_inv_comp s0 h.2] at this
  rw [pull, Matrix.mul_assoc]
  exact this.symm

theorem point2 (a : AnalyticAt ℂ p y) (b : p y ≠ 0) : ContDiffAt ℝ ∞ (distancePotential p) y ∧
    ∀ j k, antiholomorphicPartial k (fun z => distancePotential p z j) y = pullbackMetricMatrix p y j k ∧ holomorphicPartial k (fun z => distancePotential p z j) y = holomorphicPartial j (fun z => distancePotential p z k) y := by
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(wirtinger_derivs_gram_ratio a b (analyticAt_partial_deriv a j) k).1, ?_⟩⟩
  · simp only [distancePotential, div_eq_mul_inv]
    exact (contDiffAt_gram (contDiffAt_real_of_analyticAt a) (contDiffAt_real_of_analyticAt (analyticAt_partial_deriv a j))).mul ((contDiffAt_gram (contDiffAt_real_of_analyticAt a) (contDiffAt_real_of_analyticAt a)).inv (gram_self_pos b).ne')
  · refine (wirtinger_derivs_gram_ratio a b (analyticAt_partial_deriv a j) k).2.trans (Eq.trans ?_ (wirtinger_derivs_gram_ratio a b (analyticAt_partial_deriv a k) j).2.symm)
    rw [fderiv_fderiv_comm a j k, mul_comm]
end ProjectiveVarieties2.OperatorModel.PullbackMetricConstruction

namespace ProjectiveVarieties2.OperatorModel
open PullbackMetricConstruction in
theorem pullback_metric_exists_of_inputs : CoreAnalyticInputs → ProjectiveConeFacts → PullbackMetricExists := fun o cl n N Z e h => by
  have k : ∀ x (c : ComplexChart n Z.M), IsHolomorphicChart c → x ∈ c.source → ∃ q, IsLocalAnalyticLift e c q x := fun x c a b =>
    let ⟨_, _, l⟩ := h x
    ⟨_, localAnalyticLift_change_chart o l a b⟩
  choose P Q using fun x => k x _ (Z.holomorphic x) (mem_chart_source _ x)
  refine ⟨fun x => pullbackMetricMatrix (P x) (chartAt (E n) x x), fun x => ⟨posSemidef2 (val (Q x)).1.2, k x⟩, fun c q x l => ?_⟩
  have r : chartMetric (fun x => pullbackMetricMatrix (P x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] pullbackMetricMatrix q := ChartTransfer.eventuallyEq_of_chart_eventually l.2.1 ((PullbackMetricConstruction.ev l).mono fun z a => by
    obtain ⟨s, s1, s2⟩ := exists_transition_unit o cl a (Q z)
    unfold chartMetric
    rw [ChartTransfer.toP_eq_transition_to_chartAt a.2.1, c.left_inv a.2.1]
    exact pull_metric_eq (val a).1 (val (Q z)).1.1 (congrArg (chartAt (E n) z) (c.left_inv a.2.1)) (hAnalytic2 o a.1 (Z.holomorphic z) a.2.1 (Q z).2.1) s1 s2)
  refine ⟨r, (Eventually.and r l.2.2).mono fun y a => ?_⟩
  rw [a.1]
  exact PullbackMetricConstruction.point2 a.2.1 a.2.2.1
end ProjectiveVarieties2.OperatorModel
