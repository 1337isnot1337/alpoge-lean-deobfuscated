/- Reading edition
Shows that the pulled back projective metric potentials transform compatibly under
analytic lifts and smooth chart maps, then assembles these chart computations to prove
that pulled back metrics are cohomologous.
-/

import P.Varieties.L.LocalAnalyticLiftCompatibility
import P.Varieties.C.ConnectionFormChartTransformation
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.PullbackMetricCohomology
open canonicalClassExists (gram_self_ne_zero gram_smul_smul contDiffAt_gram3 hasFDerivAt_of_analyticAt2 normalizedPairing W sum_potential_mul_eq_gram_div)
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : SquareMatrix N} {y : E n}

def IsAnalyticNonzero (p : E n → E N) (y : E n) : Prop := AnalyticAt ℂ p y ∧ p y ≠ 0
theorem contDiffAt_pairing_ratio (a₀ : IsAnalyticNonzero p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (normalizedPairing g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (contDiffAt_gram3 (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((contDiffAt_gram3 c c).inv (gram_self_ne_zero a₀.2))
theorem hWitness (a : IsAnalyticNonzero p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, distancePotential p' (τ y) j * fderiv ℝ τ y v j = ∑ j, distancePotential p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((hasFDerivAt_of_analyticAt2 a').comp y (hasFDerivAt_of_analyticAt2 t)).unique (((hasFDerivAt_of_analyticAt2 u).smul (hasFDerivAt_of_analyticAt2 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := gram_self_ne_zero a.2
  have := star_ne_zero.2 s0
  rw [sum_potential_mul_eq_gram_div a', sum_potential_mul_eq_gram_div a.1, k, w, show ∀ x b c : E N, pairing2 x (b + c) = pairing2 x b + pairing2 x c from fun _ _ _ => dotProduct_add _ _ _, gram_smul_smul, gram_smul_smul, gram_smul_smul]
  field_simp
theorem connection_form_chart_transform {y₁ y₂ y₃ : E n} (b₁ : τ₀ y = y₁) (b₂ : φ y = y₂) (b₃ : φ' y₁ = y₃) (a₀ : IsAnalyticNonzero p₀ y) (a : IsAnalyticNonzero p y₂) (basisLift : IsAnalyticNonzero p₀' y₁)
    (a' : AnalyticAt ℂ p' y₃) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ y₂) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s y₂) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' y₁)
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 y₂, s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : normalizedPairing g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' y₁ ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  subst b₁ b₂ b₃
  have hSmoothFrame : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * normalizedPairing g p₀' p' φ' (τ₀ z) = s (φ z) * normalizedPairing g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [normalizedPairing, normalizedPairing, b, c.2, f.2, mulVec_smul, gram_smul_smul, gram_smul_smul, mul_inv]
    generalize (pairing2 (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have hChainRule : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((hSmoothFrame d').comp y (hasFDerivAt_of_analyticAt2 t₀)).unique (((hasFDerivAt_of_analyticAt2 t).comp y (hSmoothFrame d)).congr_of_eventuallyEq e)) v
  have hProductRule : s₀ y * fderiv ℝ (normalizedPairing g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + normalizedPairing g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (normalizedPairing g p₀ p φ) y v + normalizedPairing g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((hasFDerivAt_of_analyticAt2 u₀).mul ((hSmoothFrame (contDiffAt_pairing_ratio basisLift a' d')).comp y (hasFDerivAt_of_analyticAt2 t₀))).unique
      ((((hasFDerivAt_of_analyticAt2 u).comp y (hSmoothFrame d)).mul (hSmoothFrame (contDiffAt_pairing_ratio a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have hvBase := hWitness a₀ basisLift.1 t₀ u₀ e₀ v
  have hvShift := hWitness a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have hEqDiv := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have hEqDivSub := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq hProductRule))
  simp only [W, coordProj2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hChainRule, w, hvBase, hvShift, hEqDivSub, hEqDiv]
  field_simp
  ring

variable {Z₀ Z : KahlerManifold n} {e₀ : Z₀.M → SquareMatrix N} {e : Z.M → SquareMatrix N} {Φ : Z₀.M ≃ₜ Z.M} {c₀ d₀ : ComplexChart n Z₀.M} {c d : ComplexChart n Z.M} {x : Z₀.M}
theorem transition_apply_chart (m : x ∈ c₀.source) : (c ∘ Φ ∘ c₀.symm) (c₀ x) = c (Φ x) := congrArg (fun z => c (Φ z)) (c₀.left_inv m)
variable (o : CoreAnalyticInputs) (cl : ProjectiveConeFacts) (hSmoothFrame : PullbackChartsSmooth Φ) (q₀ : IsLocalAnalyticLift e₀ c₀ p₀ x) (q : IsLocalAnalyticLift e c p (Φ x))
include o hSmoothFrame q₀ q
theorem contDiffAt_transition : ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) (c₀ x) :=
  ((o.D1 n Z₀).2.2.2.1 c₀ (pullbackChart Φ c) ((o.D1 n Z₀).1 c₀ q₀.1).1 (((o.seriesInput n Z₀ Z Φ).1 hSmoothFrame).2 c ((o.D1 n Z).1 c q.1).1) x
    ⟨q₀.2.1, trivial, q.2.1⟩).1
theorem contDiffAt_ascending : ContDiffAt ℝ ∞ (normalizedPairing g p₀ p (c ∘ Φ ∘ c₀.symm)) (c₀ x) :=
  contDiffAt_pairing_ratio (PullbackMetricConstruction.val q₀).1 (by rw [transition_apply_chart q₀.2.1]; exact (PullbackMetricConstruction.val q).1.1) (contDiffAt_transition o hSmoothFrame q₀ q)
include cl
theorem comp_chartTransition_eq (r : normalizedPairing g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0) (l₀ : IsLocalAnalyticLift e₀ d₀ p₀' x) (l : IsLocalAnalyticLift e d p' (Φ x)) :
    W g p₀' p' (d ∘ Φ ∘ d₀.symm) (d₀ x) ∘L translateWitt c₀ d₀ (c₀ x) = W g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) := by
  obtain ⟨s₀, u₀, f₀⟩ := PullbackMetricConstruction.exists_transition_unit o cl q₀ l₀
  obtain ⟨s, u, f⟩ := PullbackMetricConstruction.exists_transition_unit o cl q l
  refine connection_form_chart_transform (τ₀ := d₀ ∘ c₀.symm) (congrArg d₀ (c₀.left_inv q₀.2.1)) (transition_apply_chart q₀.2.1) (transition_apply_chart l₀.2.1) (PullbackMetricConstruction.val q₀).1 (PullbackMetricConstruction.val q).1 (PullbackMetricConstruction.val l₀).1
    (PullbackMetricConstruction.val l).1.1 (PullbackMetricConstruction.hAnalytic2 o q₀.1 l₀.1 q₀.2.1 l₀.2.1) (PullbackMetricConstruction.hAnalytic2 o q.1 l.1 q.2.1 l.2.1) u₀ u (contDiffAt_transition o hSmoothFrame q₀ q) (contDiffAt_transition o hSmoothFrame l₀ l) ?_ f₀ f r
  have t := c₀.tendsto_symm q₀.2.1
  filter_upwards [t.eventually (PullbackMetricConstruction.ev l₀), t.eventually (Φ.continuous.continuousAt.eventually (PullbackMetricConstruction.ev q))] with z v w
  exact (transition_apply_chart v.2.1).trans (congrArg d (c.left_inv w.2.1).symm)
end ProjectiveVarieties2.OperatorModel.PullbackMetricCohomology

namespace ProjectiveVarieties2.OperatorModel
open PullbackMetricCohomology in
open canonicalClassExists (gram_self_ne_zero normalizedPairing W) in
theorem pullback_metrics_cohomologous_of_inputs : CoreAnalyticInputs → ProjectiveConeFacts → PullbackMetricsCohomologous := by
  intro o cl n N Z₀ Z e₀ e γ₀ γ Φ i₀ i hSmoothFrame h
  choose P₀ Q₀ using fun x => (i₀.1 x).2 _ (Z₀.holomorphic x) (mem_chart_source _ x)
  choose P Q using fun x => (i.1 (Φ x)).2 _ (Z.holomorphic (Φ x)) (mem_chart_source _ _)
  refine ⟨fun x => W 1 (P₀ x) (P x) (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x), fun x c₀ c h₀ h₁ m₀ m₁ => ?_⟩
  obtain ⟨p₀, q₀⟩ := (i₀.1 x).2 c₀ h₀ m₀
  obtain ⟨p, q⟩ := (i.1 _).2 c h₁ m₁
  have hNe : normalizedPairing 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0 := by
    rw [normalizedPairing, transition_apply_chart m₀, one_mulVec]
    refine mul_ne_zero ((((cl N Empty Empty.elim _).2.2.2.1 (PullbackMetricConstruction.val q₀).1.2).2.2 _ (PullbackMetricConstruction.val q).1.2).2.1 ?_) (inv_ne_zero (gram_self_ne_zero (PullbackMetricConstruction.val q₀).1.2))
    rw [(PullbackMetricConstruction.val q₀).2, (PullbackMetricConstruction.val q).2]
    exact h x
  generalize hr : normalizedPairing 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) = ρ at hNe
  refine ⟨distancePotential p₀, distancePotential p, fun y => -Complex.log (normalizedPairing 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹), (i₀.2 _ _ _ q₀).2, (i.2 _ _ _ q).2,
    (c₀.eventually_nhds _ m₀).2 ?_⟩
  have cr : ContinuousAt (fun z => normalizedPairing 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹) x :=
    ((contDiffAt_ascending (g := 1) o hSmoothFrame q₀ q).continuousAt.comp (c₀.continuousAt m₀)).mul continuousAt_const
  have m0 : normalizedPairing 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) * ρ⁻¹ ∈ Complex.slitPlane := by
    rw [hr, mul_inv_cancel₀ hNe]
    exact Complex.one_mem_slitPlane
  filter_upwards [PullbackMetricConstruction.ev q₀, Φ.continuous.continuousAt.eventually (PullbackMetricConstruction.ev q),
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with z a b m
  replace m : normalizedPairing 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have hContDiff := contDiffAt_ascending (g := 1) o hSmoothFrame a b
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp (c₀ z) (hContDiff.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun y => normalizedPairing 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹) (c₀ z)
    ((hContDiff.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero hNe)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  refine Eq.trans ?_ (comp_chartTransition_eq o cl hSmoothFrame a b r1 (Q₀ z) (Q z))
  unfold chartCovector
  rw [ChartTransfer.toP_eq_transition_to_chartAt a.2.1, c₀.left_inv a.2.1]
end ProjectiveVarieties2.OperatorModel
