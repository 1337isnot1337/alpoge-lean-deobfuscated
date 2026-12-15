/- Reading edition
Shows that a strict minimizer of the penalized objective is bounded and is close, in mean
square, to sampled generic fiber points, with an explicit error of order rϑ² plus a
collision term.
-/

module

public import P.PrimeCoordinates.S.SampledGenericFiberScoreBoundsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
open MetricCone Finset

theorem intervalIntegral_le_lintegral_toReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞)
    (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) : ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf)]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hg ?_)
  exact (lintegral_mono fun t => h t).trans (setLIntegral_le_lintegral _ _)

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM)

theorem firstMoment_evalAt (s : K) (ξ : Filtration2 L.S) : (L.evalAt s ξ).mean2 = ξ.mean2 := Filtration2.degree_map2 _ _ _ ξ

theorem nonempty_lift_int {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : Filtration2 L.S, (∀ s, L.evalAt s H = (inducedGrading hM hc U).eval2 (s, 1)) ∧
      L.totalDegree2 H ≤ ENNReal.ofReal (inducedGrading hM hc U).degree4 ∧
      ∀ (ξ : Filtration2 L.S) (R : ℝ), 0 ≤ R → IsBoundedBy ξ R → L.totalDegree2 ξ ≠ ∞ →
        ∑ v, pairing2 (Filtration2.indicator2 (U v)) (L.evalAt (c v) ξ) - (L.totalDegree2 ξ).toReal ≤ pairing2 ξ H := by
  obtain ⟨H, homogeneousEvaluation, third_joint_of_generation_and_bounds, hip⟩ := L.hn (chartData3 c hc U)
  have ev : ∀ s, L.evalAt s H = (inducedGrading hM hc U).eval2 (s, 1) := fun s => Filtration2.ext (funext (homogeneousEvaluation s))
  refine ⟨H, ev, third_joint_of_generation_and_bounds, fun ξ R hR hξ fin => ?_⟩
  have hGramEvalAtU : ∀ v, pairing2 (Filtration2.indicator2 (U v)) (L.evalAt (c v) ξ) = -R * val (U v) +
      ∫ a in -R..R, pairing2 (Filtration2.indicator2 ((L.evalAt (c v) ξ).step a)) (Filtration2.indicator2 (U v)) := fun v => by
    have hr := (L.evalAt_bounded_iff (c v)).2 hξ
    rw [inner_comm, Filtration2.inner_eq_integral_of_step_bounds hR hr.1 hr.2, Filtration2.degree_indicator]
  have i₁ : ∀ v, IntervalIntegrable (fun a => pairing2 (Filtration2.indicator2 ((L.evalAt (c v) ξ).step a)) (Filtration2.indicator2 (U v)))
      volume (-R) R := fun v => Filtration2.intervalIntegrable_inner_indicator _ _ _ _
  have i₂ : IntervalIntegrable (fun a => ∑ v, pairing2 (Filtration2.indicator2 ((L.evalAt (c v) ξ).step a)) (Filtration2.indicator2 (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => i₁ v).congr fun a _ => by simp
  have i₃ := Filtration2.intervalIntegrable_inner_indicator ξ H (-R) R
  have key := intervalIntegral_le_lintegral_toReal (by linarith : -R ≤ R) (g := fun a => L.dg (ξ.step a))
    (f := fun a => ∑ v, pairing2 (Filtration2.indicator2 ((L.evalAt (c v) ξ).step a)) (Filtration2.indicator2 (U v)) -
      pairing2 (Filtration2.indicator2 (ξ.step a)) H) (i₂.sub i₃) fin fun a => by
    by_cases hx : L.dg (ξ.step a) = ∞
    · simp [hx]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hip U c (fun _ => rfl) (fun _ => rfl) (ξ.step a) hx
    simp only [Filtration2.inner_indicator_indicator, inf_comm] at this ⊢
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub i₂ i₃,
    intervalIntegral.integral_finsetSum fun v _ => i₁ v] at key
  change _ ≤ (L.totalDegree2 ξ).toReal at key
  rw [Filtration2.inner_eq_integral_of_step_bounds hR hξ.1 hξ.2, ← firstMoment_evalAt L 0, ev, chart_fiber_firstMoment]
  simp only [hGramEvalAtU, sum_add_distrib, ← mul_sum]
  exact sub_le_iff_le_add'.2 (by linarith [key])

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ}
  {z : ι → M.F} {ξ : Filtration2 L.S}

def sampledPenalizedCorrelation (L : EvaluationTransfer M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : Filtration2 L.S)
    (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mean2 + ϑ * (∑ v, pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (L.evalAt (ν (σ v)) ξ) - (L.totalDegree2 ξ).toReal)

theorem expect_sampledPenalizedCorrelation (hTheta13 : 0 < ϑ) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) (ξ : Filtration2 L.S) :
    (𝔼 σ : Fin (2 * r) → ι, sampledPenalizedCorrelation L ν ϑ r z ξ σ) = L.penalizedCorrelation ν ϑ z ξ := by
  have hGramEvalAtZ : ∀ i, pairing2 (z i) (L.evalAt (ν i) ξ) = -(r * ϑ) * ξ.mean2 +
      ϑ * ∑ v, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (L.evalAt (ν i) ξ) := fun i => by
    rw [gram_eq_sum_of_discrete_bounded hTheta13 (hz i), firstMoment_evalAt]; rfl
  have node : ∀ v : Fin (2 * r), (𝔼 σ : Fin (2 * r) → ι, pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v))
      (L.evalAt (ν (σ v)) ξ)) = 𝔼 i, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (L.evalAt (ν i) ξ) :=
    fun v => expect_coordinate_eq_expect (fun i => pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (L.evalAt (ν i) ξ)) v
  simp only [sampledPenalizedCorrelation, EvaluationTransfer.penalizedCorrelation, hGramEvalAtZ, mul_sub, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, Fintype.expect_const, expect_sum_comm, node]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem sampledPenalizedCorrelation_le (hξ : IsBoundedBy ξ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    sampledPenalizedCorrelation L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  have hn : norm2 ξ ≤ r * ϑ := norm_le_of_bounded2 L.valueEqOne (by positivity) hξ
  have h₁ := (abs_le.1 ((abs_degree_le L.valueEqOne ξ).trans hn)).1
  have h₂ : ∑ v, pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (L.evalAt (ν (σ v)) ξ) ≤ 2 * r * (r * ϑ) := by
    refine (Finset.sum_le_sum fun v _ => (le_abs_self _).trans ((abs_gram_indicator_le_norm hm _ _).trans
      ((L.norm_evalAt _ ξ).le.trans hn))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h₃ := mul_le_mul_of_nonneg_left (by linarith [(L.totalDegree2 ξ).toReal_nonneg] :
    _ - (L.totalDegree2 ξ).toReal ≤ 2 * r * (r * ϑ)) ϑ.coe_nonneg
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ r * ϑ)
  have h₅ : -(r * ϑ) * ξ.mean2 ≤ ((r : ℝ) * ϑ) ^ 2 := by nlinarith [h₄]
  have h₆ : (ϑ : ℝ) * (2 * r * (r * ϑ)) = 2 * ((r : ℝ) * ϑ) ^ 2 := by ring
  rw [sampledPenalizedCorrelation]
  linarith

theorem strictMinimizer_bounded (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, IsBoundedBy (z i) (r * ϑ)) (hξ : L.IsStrictMinimizer ν ϑ z ξ) : IsBoundedBy ξ (r * ϑ) := by
  have hThetaPos : (0 : ℝ) < ϑ := hTheta13
  obtain ⟨ζ, hζ, hr⟩ := L.exists_strict_minimizer hν hThetaPos (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hπ hThetaPos.le]) z hz
  have := hξ.distBound2 hζ
  simp only [dist_self, expect_const_zero] at this
  rwa [dist_le_zero.1 this]

theorem exists_genericFiber_lift_dist_sq_le (hξ : L.IsStrictMinimizer ν ϑ z ξ) (range : IsBoundedBy ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : Filtration2 L.S, (∀ s, L.evalAt s Ξ = genericFiberPoint hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ symmetricTowerExcess hM ν ϑ r z σ + norm2 ξ ^ 2 - sampledPenalizedCorrelation L ν ϑ r z ξ σ := by
  obtain ⟨H, homogeneousEvaluation, third_joint_of_generation_and_bounds, hip⟩ := nonempty_lift_int L h (component2 ϑ r z σ)
  have ev : ∀ s, L.evalAt s ((ϑ • H).translate2 (-(r * ϑ))) = genericFiberPoint hM ν ϑ r z σ s := fun s => by
    rw [EvaluationTransfer.evalAt_translate, EvaluationTransfer.evalAt_smul, homogeneousEvaluation, genericFiberPoint_of_injective hM h]
  refine ⟨_, ev, ?_⟩
  have hH : L.totalDegree2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top third_joint_of_generation_and_bounds
  have A := hξ.correlation_le_gram (ζ := (ϑ • H).translate2 (-(r * ϑ))) (by
    rw [EvaluationTransfer.totalDegree_translate, EvaluationTransfer.totalDegree_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hH)
  have lift := mul_le_mul_of_nonneg_left (hip ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have deg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (saturatedFiltration_degree_nonneg _) third_joint_of_generation_and_bounds)
    (sq_nonneg (ϑ : ℝ))
  simp only [EvaluationTransfer.penalizedCorrelation, ev, EvaluationTransfer.totalDegree_translate, EvaluationTransfer.totalDegree_smul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Filtration2.inner_translate_left, inner_smul_left2] at A
  rw [dist_sq_eq_norm_sq_sub_inner, Filtration2.inner_translate_left, inner_smul_left2, ← L.norm_evalAt 0, ev, symmetricTowerExcess, sampledPenalizedCorrelation,
    chartDegreeWeight_of_injective hM h, inner_comm H]
  rw [inner_comm H] at A
  simp only [Function.comp] at lift
  nlinarith

theorem exists_uniform_sample_error_bound (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) (hξ : L.IsStrictMinimizer ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (genericFiberPoint hM ν ϑ r z σ s) (L.evalAt s ξ) ^ 2 ≤ err σ := by
  have range := strictMinimizer_bounded hTheta13 hν hπ (fun i => (hz i).2) hξ
  refine ⟨fun σ => symmetricTowerExcess hM ν ϑ r z σ + norm2 ξ ^ 2 - sampledPenalizedCorrelation L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * badLocus ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · obtain ⟨Ξ, -, hd⟩ := exists_genericFiber_lift_dist_sq_le hξ range h
      simp only [badLocus, h, ite_true, mul_zero, add_zero]
      exact (sq_nonneg _).trans hd
    · simp only [badLocus, h, ite_false, mul_one, sample_score_zero_of_not_injective hM h]
      nlinarith [sampledPenalizedCorrelation_le (ν := ν) (z := z) range σ, sq_nonneg (norm2 ξ)]
  · have e := mul_le_mul_of_nonneg_left (expect_badLocus_le (r := r) hν)
      (by positivity : (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2)
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
      expect_sampledPenalizedCorrelation hTheta13 hz, hξ.correlation_eq_norm_sq]
    nlinarith [expect_sample_score_le hM hTheta13 hν hz]
  · obtain ⟨Ξ, homogeneousEvaluation, hd⟩ := exists_genericFiber_lift_dist_sq_le hξ range h
    rw [← homogeneousEvaluation s]
    refine (pow_le_pow_left₀ dist_nonneg (L.dist_evalAt_le s Ξ ξ) 2).trans (hd.trans_eq ?_)
    simp [badLocus, h]

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
