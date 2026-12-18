/- Reading edition
For M.mass2 = 1, 0 < ϑ, HasBoundedFibers ν π and (ϑ, r ϑ)-discrete bounded z,
bounds the expected sample score of genericFiberPoint by 4 r ϑ^2 + 8 r^4 π ϑ^2
via 2 ϑ single-coordinate update stability and a 2 r^2 π collision bound.
-/

module

public import P.PrimeCoordinates.C.ChartGenericFiberMomentsAndStability
public import P.PrimeCoordinates.U.UniformResamplingAndCollisionBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
open MetricCone Finset

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass2 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev component2 (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  stepWindow ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem genericFiberPoint_of_injective (h : Function.Injective (ν ∘ σ)) (s : K) :
    genericFiberPoint hM ν ϑ r z σ s = (ϑ • (chartFiltration hM h (component2 ϑ r z σ)).eval2 (s, 1)).translate2 (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem genericFiberPoint_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : genericFiberPoint hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem chartDegreeWeight_of_injective (h : Function.Injective (ν ∘ σ)) : chartDegreeWeight hM ν ϑ r z σ = ϑ ^ 2 * (chartFiltration hM h (component2 ϑ r z σ)).degree4 :=
  dite_eq_left h
omit [Fintype ι] in
theorem chartDegreeWeight_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) : chartDegreeWeight hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem gram_genericFiberPoint (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    pairing2 u (genericFiberPoint hM ν ϑ r z σ s) = -(r * ϑ) * u.firstMoment + ϑ * pairing2 u ((chartFiltration hM h (component2 ϑ r z σ)).eval2 (s, 1)) := by
  rw [genericFiberPoint_of_injective hM h, Filtration2.inner_translate_right, inner_smul_right2, add_comm]

omit [Fintype ι] in
theorem firstMoment_genericFiberPoint (h : Function.Injective (ν ∘ σ)) (s : K) :
    (genericFiberPoint hM ν ϑ r z σ s).firstMoment = -(r * ϑ) + ϑ * ∑ v, val (component2 ϑ r z σ v) := by
  have : mass2 (M.Sub Unit) = 1 := hM
  rw [genericFiberPoint_of_injective hM h, Filtration2.firstMoment_translate, Filtration2.firstMoment_smul, chart_fiber_firstMoment, this, mul_one, add_comm]

omit [Fintype ι] in
theorem norm_sq_genericFiberPoint (h : Function.Injective (ν ∘ σ)) (s : K) : norm2 (genericFiberPoint hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (genericFiberPoint hM ν ϑ r z σ s).firstMoment +
      ϑ * (-(r * ϑ) * ∑ v, val (component2 ϑ r z σ v) + ϑ * norm2 ((chartFiltration hM h (component2 ϑ r z σ)).eval2 (s, 1)) ^ 2) := by
  rw [← inner_self, gram_genericFiberPoint hM h, inner_comm, gram_genericFiberPoint hM h, chart_fiber_firstMoment, inner_self]

omit [Fintype ι] in
theorem genericFiberPoint_bounded (σ : Fin (2 * r) → ι) (s : K) : IsBoundedBy (genericFiberPoint hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [genericFiberPoint_of_not_injective hM h]
    exact zero_bounded2 (by positivity)
  rw [genericFiberPoint_of_injective hM h]
  rcases eq_or_ne ϑ 0 with rfl | hTheta13
  · simpa [MetricCone.zero_smul'] using zero_bounded2 (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hTheta13, sub_self, zero_div, chart_fiber_step_zero]
  · rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hTheta13, chart_fiber_step_eq_bot_of_card_lt]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem norm_genericFiberPoint_le (σ : Fin (2 * r) → ι) (s : K) : norm2 (genericFiberPoint hM ν ϑ r z σ s) ≤ r * ϑ :=
  norm_le_of_bounded2 hM (by positivity) (genericFiberPoint_bounded hM σ s)

omit [Fintype ι] in
theorem norm_sq_add_chartDegreeWeight_le (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm2 (genericFiberPoint hM ν ϑ r z σ s) ^ 2 + chartDegreeWeight hM ν ϑ r z σ ≤ -(r * ϑ) * (genericFiberPoint hM ν ϑ r z σ s).firstMoment +
      ϑ * ∑ v, pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (genericFiberPoint hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (chart_fiber_norm_sq_add_degree_le hM h (component2 ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [norm_sq_genericFiberPoint hM h, chartDegreeWeight_of_injective hM h, gram_genericFiberPoint hM h, Filtration2.firstMoment_indicator, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem dist_genericFiberPoint_update_le (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (genericFiberPoint hM ν ϑ r z (Function.update σ v i) s) (genericFiberPoint hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [genericFiberPoint_of_injective hM h, genericFiberPoint_of_injective hM h', Filtration2.dist_translate_translate, MetricCone.dist_smul_smul2, mul_comm]
  refine mul_le_mul_of_nonneg_right (dist_chart_fibers_le_two_of_agree_off hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [component2, Function.update_of_ne hw]

open Classical in
def noninjectiveIndicator (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem gram_update_sub_gram_le (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    pairing2 (Filtration2.indicator2 U) (genericFiberPoint hM ν ϑ r z (Function.update σ v i) s) - pairing2 (Filtration2.indicator2 U) (genericFiberPoint hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * noninjectiveIndicator ν (Function.update σ v i) + r * ϑ * noninjectiveIndicator ν σ := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((abs_gram_indicator_le_norm hm U _).trans (norm_genericFiberPoint_le hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((abs_gram_indicator_le_norm hm U _).trans
    (norm_genericFiberPoint_le hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [noninjectiveIndicator, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (inner_sub_le_norm_mul_dist _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (norm_indicator_le_one hm U)).trans
      (dist_genericFiberPoint_update_le hM v i h h' s))
  · rw [genericFiberPoint_of_not_injective hM h', inner_zero_right2]; linarith
  · rw [genericFiberPoint_of_not_injective hM h, inner_zero_right2]; linarith
  · rw [genericFiberPoint_of_not_injective hM h, genericFiberPoint_of_not_injective hM h', inner_zero_right2]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem expect_noninjectiveIndicator_le (hν : HasBoundedFibers ν π) : (𝔼 σ : Fin (2 * r) → ι, noninjectiveIndicator ν σ) ≤ 2 * r ^ 2 * π := by
  refine (expect_noninjective_indicator_le hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem expect_sample_gram_gap_le (hν : HasBoundedFibers ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (genericFiberPoint hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z (Function.update σ v i) (ν i)) -
        pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * noninjectiveIndicator ν (Function.update σ v i) + r * ϑ * noninjectiveIndicator ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => gram_update_sub_gram_le hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_update_eq_expect (noninjectiveIndicator ν) v] at step
  rw [expect_sub_distrib, ← expect_update_eq_expect _ v]
  simp only [component2, Function.update_self]
  have := mul_le_mul_of_nonneg_left (expect_noninjectiveIndicator_le (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def sampleScore (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  norm2 (genericFiberPoint hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, pairing2 (z i) (genericFiberPoint hM ν ϑ r z σ (ν i))) + chartDegreeWeight hM ν ϑ r z σ

omit [Nonempty ι] in
theorem sample_score_zero_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) : sampleScore hM ν ϑ r z σ = 0 := by
  simp [sampleScore, genericFiberPoint_of_not_injective hM h, chartDegreeWeight_of_not_injective hM h, inner_zero_right2, normOf_zero]

theorem sample_score_le_sum_gram_gaps (hTheta13 : 0 < ϑ) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    sampleScore hM ν ϑ r z σ ≤ ϑ * ∑ v, (pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (genericFiberPoint hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [sample_score_zero_of_not_injective hM h, genericFiberPoint_of_not_injective hM h, inner_zero_right2]
  have key := norm_sq_add_chartDegreeWeight_le hM (ϑ := ϑ) (z := z) h 0
  have hFiberEq : ∀ i, pairing2 (z i) (genericFiberPoint hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (genericFiberPoint hM ν ϑ r z σ 0).firstMoment +
      ϑ * ∑ v, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z σ (ν i)) := fun i => by
    rw [gram_eq_sum_of_discrete_bounded hTheta13 (hz i), firstMoment_genericFiberPoint hM h, firstMoment_genericFiberPoint hM h]
    rfl
  simp only [sampleScore, hFiberEq, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem expect_sample_score_le (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, sampleScore hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => sample_score_le_sum_gram_gaps hM hTheta13 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => expect_sample_gram_gap_le hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
