/- Reading edition
Combines evaluation transfer and sampled correlation estimates to bound the expected
squared approximation error uniformly over evaluation points for collision-free samples.
-/

module

public import P.PrimeCoordinates.S.SampledGenericFiberScoreBounds

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
open MetricCone Finset

theorem intervalIntegral_le_lintegral_toReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} (L : EvaluationTransfer M hM)

theorem firstMoment_evalAt (s : K) (ξ : Filtration2 L.S) : (L.evalAt s ξ).mean2 = ξ.mean2 := Filtration2.degree_map2 _ _ _ ξ

theorem nonempty_lift_int {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : Filtration2 L.S, (∀ s, L.evalAt s H = (inducedGrading hM hc U).eval2 (s, 1)) ∧ L.totalDegree2 H ≤ ENNReal.ofReal (inducedGrading hM hc U).degree4 ∧
      ∀ (ξ : Filtration2 L.S) (R : ℝ), 0 ≤ R → IsBoundedBy ξ R → L.totalDegree2 ξ ≠ ∞ →
        ∑ v, pairing2 (Filtration2.indicator2 (U v)) (L.evalAt (c v) ξ) - (L.totalDegree2 ξ).toReal ≤ pairing2 ξ H := by
  obtain ⟨H, homogeneousEvaluation, third_joint_of_generation_and_bounds, hdeg⟩ := L.hn (chartData3 c hc U)
  have ev : ∀ s, L.evalAt s H = (inducedGrading hM hc U).eval2 (s, 1) := fun s => Filtration2.ext (funext (homogeneousEvaluation s))
  refine ⟨H, ev, third_joint_of_generation_and_bounds, fun ξ R hR hξ fin => ?_⟩
  have mean : H.mean2 = ∑ v, val (U v) := by rw [← firstMoment_evalAt L 0, ev, chart_fiber_firstMoment]
  have node : ∀ v, pairing2 (Filtration2.indicator2 (U v)) (L.evalAt (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, pairing2 (Filtration2.indicator2 ((L.evalAt (c v) ξ).step a)) (Filtration2.indicator2 (U v)) := fun v => by
    have := (L.evalAt_bounded_iff (c v)).2 hξ
    rw [inner_comm, Filtration2.inner_eq_integral_of_step_bounds hR this.1 this.2, Filtration2.degree_indicator]
  have hEvalInnerIntegrable := fun v => Filtration2.intervalIntegrable_inner_indicator (L.evalAt (c v) ξ) (Filtration2.indicator2 (U v)) (-R) R
  have hInnerIntegrable := Filtration2.intervalIntegrable_inner_indicator ξ H (-R) R
  have hGramSumIntegrable : IntervalIntegrable (fun a => ∑ v, pairing2 (Filtration2.indicator2 ((L.evalAt (c v) ξ).step a)) (Filtration2.indicator2 (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => hEvalInnerIntegrable v).congr fun a _ => by simp
  have key := intervalIntegral_le_lintegral_toReal (by linarith) (hGramSumIntegrable.sub hInnerIntegrable) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hdeg U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [Filtration2.inner_indicator_indicator, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub hGramSumIntegrable hInnerIntegrable, intervalIntegral.integral_finsetSum fun v _ => hEvalInnerIntegrable v] at key
  rw [Filtration2.inner_eq_integral_of_step_bounds hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, EvaluationTransfer.totalDegree2]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : Filtration2 L.S}

def sampledPenalizedCorrelation (L : EvaluationTransfer M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : Filtration2 L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mean2 + ϑ * (∑ v, pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (L.evalAt (ν (σ v)) ξ) - (L.totalDegree2 ξ).toReal)

theorem expect_sampledPenalizedCorrelation (hComparisonStep : 0 < ϑ) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) (ξ : Filtration2 L.S) :
    (𝔼 σ : Fin (2 * r) → ι, sampledPenalizedCorrelation L ν ϑ r z ξ σ) = L.penalizedCorrelation ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (L.evalAt (ν (σ v)) ξ)) =
      𝔼 i, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (L.evalAt (ν i) ξ) := fun v =>
    expect_coordinate_eq_expect (fun i => pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (L.evalAt (ν i) ξ)) v
  have hGramExpansion : ∀ i, pairing2 (z i) (L.evalAt (ν i) ξ) =
      -(r * ϑ) * ξ.mean2 + ϑ * ∑ v, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (L.evalAt (ν i) ξ) := fun i => by
    rw [gram_eq_sum_of_discrete_bounded hComparisonStep (hz i), firstMoment_evalAt]
    rfl
  simp only [sampledPenalizedCorrelation, EvaluationTransfer.penalizedCorrelation, hGramExpansion, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem sampledPenalizedCorrelation_le (hξ : IsBoundedBy ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : sampledPenalizedCorrelation L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have norm2 := norm_le_of_bounded2 L.mass_eq_one2 h₀ hξ
  have mean := (abs_le.1 ((abs_degree_le L.mass_eq_one2 ξ).trans norm2)).1
  have hGramSumLeCardMul := sum_le_card_nsmul univ (fun v => pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (L.evalAt (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((abs_gram_indicator_le_norm hm _ _).trans ((L.norm_evalAt _ ξ).trans_le norm2))
  rw [card_fin, nsmul_eq_mul] at hGramSumLeCardMul
  push_cast at hGramSumLeCardMul
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.totalDegree2 ξ).toReal_nonneg).trans hGramSumLeCardMul) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [sampledPenalizedCorrelation]
  linarith

theorem strictMinimizer_bounded (hComparisonStep : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, IsBoundedBy (z i) (r * ϑ))
    (hξ : L.IsStrictMinimizer ν ϑ z ξ) : IsBoundedBy ξ (r * ϑ) := by
  obtain ⟨approxFamily, h', range⟩ := L.exists_strict_minimizer hν (show (0 : ℝ) < ϑ from hComparisonStep) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ approxFamily ≤ 0 := by simpa using hξ.distBound2 h'
  rwa [dist_le_zero.1 this]

theorem exists_genericFiber_lift_dist_sq_le (hξ : L.IsStrictMinimizer ν ϑ z ξ) (range : IsBoundedBy ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : Filtration2 L.S, (∀ s, L.evalAt s Ξ = genericFiberPoint hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ symmetricTowerExcess hM ν ϑ r z σ + norm2 ξ ^ 2 - sampledPenalizedCorrelation L ν ϑ r z ξ σ := by
  obtain ⟨H, homogeneousEvaluation, third_joint_of_generation_and_bounds, hdeg⟩ := nonempty_lift_int L h (component2 ϑ r z σ)
  have ev : ∀ s, L.evalAt s ((ϑ • H).translate2 (-(r * ϑ))) = genericFiberPoint hM ν ϑ r z σ s := fun s => by
    rw [L.evalAt_translate, L.evalAt_smul, homogeneousEvaluation, genericFiberPoint_of_injective hM h]
  refine ⟨_, ev, ?_⟩
  have gradedPencilPoint : L.totalDegree2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top third_joint_of_generation_and_bounds
  have hTranslateScale : L.totalDegree2 ((ϑ • H).translate2 (-(r * ϑ))) = ϑ * L.totalDegree2 H := by rw [L.totalDegree_translate, L.totalDegree_smul]
  have up := hξ.correlation_le_gram (ζ := (ϑ • H).translate2 (-(r * ϑ))) (hTranslateScale ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top gradedPencilPoint)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (saturatedFiltration_degree_nonneg _) third_joint_of_generation_and_bounds) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (hdeg ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : pairing2 ((ϑ • H).translate2 (-(r * ϑ))) ξ = ϑ * pairing2 ξ H + -(r * ϑ) * ξ.mean2 := by
    rw [Filtration2.inner_translate_left, inner_smul_left2, inner_comm]
  simp only [EvaluationTransfer.penalizedCorrelation, ev, hTranslateScale, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [dist_sq_eq_norm_sq_sub_inner, symmetricTowerExcess, ← ev 0, L.norm_evalAt, chartDegreeWeight_of_injective hM h, sampledPenalizedCorrelation]
  linarith

theorem exists_uniform_sample_error_bound (hComparisonStep : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ))
    (hξ : L.IsStrictMinimizer ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (genericFiberPoint hM ν ϑ r z σ s) (L.evalAt s ξ) ^ 2 ≤ err σ := by
  have range := strictMinimizer_bounded hComparisonStep hν hπ (fun i => (hz i).2) hξ
  have hDistSqBound : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (genericFiberPoint hM ν ϑ r z σ s) (L.evalAt s ξ) ^ 2 ≤
      symmetricTowerExcess hM ν ϑ r z σ + norm2 ξ ^ 2 - sampledPenalizedCorrelation L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, hLiftBound⟩ := exists_genericFiber_lift_dist_sq_le hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.dist_evalAt_le s Ξ ξ) 2).trans hLiftBound
  refine ⟨fun σ => symmetricTowerExcess hM ν ϑ r z σ + norm2 ξ ^ 2 - sampledPenalizedCorrelation L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * badLocus ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [badLocus, h] using (sq_nonneg _).trans (hDistSqBound σ h 0)
    · have := sampledPenalizedCorrelation_le (ν := ν) (z := z) range σ
      simp only [badLocus, h, ite_false, sample_score_zero_of_not_injective hM h]
      linarith [sq_nonneg (norm2 ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, expect_sampledPenalizedCorrelation hComparisonStep hz,
      hξ.correlation_eq_norm_sq]
    have h₁ := expect_sample_score_le hM hComparisonStep hν hz
    have h₂ := mul_le_mul_of_nonneg_left (expect_badLocus_le (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [badLocus, h] using hDistSqBound σ h s

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
