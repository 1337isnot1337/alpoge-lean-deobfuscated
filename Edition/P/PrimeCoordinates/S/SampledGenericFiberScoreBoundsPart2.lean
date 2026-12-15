/- Reading edition
Bounds the expected symmetric excess score of generic fiber points built from random index
samples, through norm, first moment, Gram identities, perturbation estimates, and
collision probability for noninjective samples.
-/

module

public import P.PrimeCoordinates.C.ChartFiberPointProperties
public import P.PrimeCoordinates.R.RandomAssignmentCollisionBounds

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
    genericFiberPoint hM ν ϑ r z σ s = (ϑ • (inducedGrading hM h (component2 ϑ r z σ)).eval2 (s, 1)).translate2 (-(r * ϑ)) :=
  dite_eq_left h

omit [Fintype ι] in
theorem genericFiberPoint_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : genericFiberPoint hM ν ϑ r z σ s = 0 :=
  dite_eq_right h

omit [Fintype ι] in
theorem chartDegreeWeight_of_injective (h : Function.Injective (ν ∘ σ)) :
    chartDegreeWeight hM ν ϑ r z σ = ϑ ^ 2 * (inducedGrading hM h (component2 ϑ r z σ)).degree4 := dite_eq_left h

omit [Fintype ι] in
theorem chartDegreeWeight_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) : chartDegreeWeight hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem gram_genericFiberPoint (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    pairing2 u (genericFiberPoint hM ν ϑ r z σ s) =
      -(r * ϑ) * u.mean2 + ϑ * pairing2 u ((inducedGrading hM h (component2 ϑ r z σ)).eval2 (s, 1)) := by
  rw [genericFiberPoint_of_injective hM h, Filtration2.inner_translate_right, inner_smul_right2]
  ring

omit [Fintype ι] in
theorem firstMoment_genericFiberPoint (h : Function.Injective (ν ∘ σ)) (s : K) :
    (genericFiberPoint hM ν ϑ r z σ s).mean2 = -(r * ϑ) + ϑ * ∑ v, val (component2 ϑ r z σ v) := by
  have m : mass2 (M.Sub Unit) = 1 := hM
  rw [genericFiberPoint_of_injective hM h, Filtration2.degree_translate, Filtration2.degree_smul, chart_fiber_firstMoment, m]
  ring

omit [Fintype ι] in
theorem norm_sq_genericFiberPoint (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm2 (genericFiberPoint hM ν ϑ r z σ s) ^ 2 =
      -(r * ϑ) * (genericFiberPoint hM ν ϑ r z σ s).mean2 +
        ϑ * (-(r * ϑ) * ∑ v, val (component2 ϑ r z σ v) +
          ϑ * norm2 ((inducedGrading hM h (component2 ϑ r z σ)).eval2 (s, 1)) ^ 2) := by
  have m : mass2 (M.Sub Unit) = 1 := hM
  rw [firstMoment_genericFiberPoint hM h, ← inner_self (genericFiberPoint hM ν ϑ r z σ s), genericFiberPoint_of_injective hM h, Filtration2.inner_translate_left,
    Filtration2.inner_translate_right, inner_self, normOf_smul, Filtration2.degree_translate, Filtration2.degree_smul, chart_fiber_firstMoment, m]
  ring

omit [Fintype ι] in
theorem genericFiberPoint_bounded (σ : Fin (2 * r) → ι) (s : K) : IsBoundedBy (genericFiberPoint hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [genericFiberPoint_of_injective hM h]
    rcases eq_or_ne ϑ 0 with rfl | hTheta13
    · simpa using (isBoundedBy_zero le_rfl : IsBoundedBy (0 : M.F) 0)
    have hThetaPos : (0 : ℝ) < ϑ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hTheta13)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Filtration2.step_translate, sub_self, Filtration2.smul_step_of_ne_zero hTheta13, zero_div]
      exact chart_fiber_step_zero hM h _ s
    · rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hTheta13]
      refine chart_fiber_step_eq_bot_of_card_lt hM h _ s ?_
      rw [lt_div_iff₀ hThetaPos]
      push_cast
      linarith
  · rw [genericFiberPoint_of_not_injective hM h]
    exact isBoundedBy_zero (by positivity)

omit [Fintype ι] in
theorem norm_genericFiberPoint_le (σ : Fin (2 * r) → ι) (s : K) : norm2 (genericFiberPoint hM ν ϑ r z σ s) ≤ r * ϑ :=
  norm_le_of_bounded2 hM (by positivity) (genericFiberPoint_bounded hM σ s)

omit [Fintype ι] in
theorem norm_sq_add_chartDegreeWeight_le (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm2 (genericFiberPoint hM ν ϑ r z σ s) ^ 2 + chartDegreeWeight hM ν ϑ r z σ ≤
      -(r * ϑ) * (genericFiberPoint hM ν ϑ r z σ s).mean2 +
        ϑ * ∑ v, pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (genericFiberPoint hM ν ϑ r z σ (ν (σ v))) := by
  have key := mul_le_mul_of_nonneg_left (chart_fiber_norm_sq_add_degree_le hM h (component2 ϑ r z σ) s)
    (sq_nonneg (ϑ : ℝ))
  simp only [Function.comp_apply] at key
  simp only [norm_sq_genericFiberPoint hM h, chartDegreeWeight_of_injective hM h, gram_genericFiberPoint hM h, Filtration2.degree_indicator, sum_add_distrib,
    ← mul_sum]
  nlinarith

omit [Fintype ι] in
theorem dist_genericFiberPoint_update_le (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (genericFiberPoint hM ν ϑ r z (Function.update σ v i) s) (genericFiberPoint hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  have d := dist_chart_fibers_le_two_of_agree_off hM h' (component2 ϑ r z (Function.update σ v i)) h (component2 ϑ r z σ) v
    (fun w hw => by simp [component2, Function.update_of_ne hw]) s
  rw [genericFiberPoint_of_injective hM h', genericFiberPoint_of_injective hM h, Filtration2.dist_translate_translate, MetricCone.dist_smul_smul]
  nlinarith [ϑ.2]

open Classical in
def badLocus (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem gram_update_sub_gram_le (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    pairing2 (Filtration2.indicator2 U) (genericFiberPoint hM ν ϑ r z (Function.update σ v i) s) -
             pairing2 (Filtration2.indicator2 U) (genericFiberPoint hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * badLocus ν (Function.update σ v i) + r * ϑ * badLocus ν σ := by
  have bv (τ : Fin (2 * r) → ι) : (Function.Injective (ν ∘ τ) → badLocus ν τ = 0) ∧
      (¬ Function.Injective (ν ∘ τ) → badLocus ν τ = 1) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have hn (τ : Fin (2 * r) → ι) := abs_le.1 ((abs_gram_indicator_le_norm (L := M.Sub Unit) hM U _).trans
    (norm_genericFiberPoint_le (ν := ν) (ϑ := ϑ) (z := z) hM τ s))
  have hA := hn (Function.update σ v i)
  have hB := hn σ
  have h0 : (0 : ℝ) ≤ ϑ := ϑ.2
  by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    by_cases h : Function.Injective (ν ∘ σ)
  · have q := inner_four_point_le (Filtration2.indicator2 U) (0 : M.F) (genericFiberPoint hM ν ϑ r z (Function.update σ v i) s)
      (genericFiberPoint hM ν ϑ r z σ s)
    have e := mul_le_mul (norm_from_zero_bool_indicator_le_one (L := M.Sub Unit) hM U)
      (dist_genericFiberPoint_update_le (ϑ := ϑ) (z := z) hM v i h h' s) dist_nonneg zero_le_one
    rw [gram_zero_left4, gram_zero_left4] at q
    change _ ≤ norm2 (Filtration2.indicator2 U) * _ at q
    rw [(bv _).1 h', (bv _).1 h]
    linarith
  · rw [genericFiberPoint_of_not_injective hM h, inner_zero_right2, (bv _).1 h', (bv _).2 h]
    nlinarith
  · rw [genericFiberPoint_of_not_injective hM h', inner_zero_right2, (bv _).2 h', (bv _).1 h]
    nlinarith
  · rw [genericFiberPoint_of_not_injective hM h', genericFiberPoint_of_not_injective hM h, inner_zero_right2, (bv _).2 h', (bv _).2 h]
    nlinarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem expect_badLocus_le (hν : HasBoundedFibers ν π) : (𝔼 σ : Fin (2 * r) → ι, badLocus ν σ) ≤ 2 * r ^ 2 * π := by
  refine (expect_noninjective_indicator_le hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem expect_sample_gram_gap_le (hν : HasBoundedFibers ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (genericFiberPoint hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z σ (ν i)))) ≤
        2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have first := expect_update_eq_expect
    (fun σ => pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (genericFiberPoint hM ν ϑ r z σ (ν (σ v)))) v
  simp only [component2, Function.update_self] at first
  rw [expect_sub_distrib, ← first, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  have h0 : (0 : ℝ) ≤ r * ϑ := by positivity
  refine (expect_le_expect fun σ _ => expect_le_expect fun i _ =>
    gram_update_sub_gram_le hM v i (stepWindow ϑ r (z i) v) (ν i)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_update_eq_expect (badLocus ν) v]
  nlinarith [mul_le_mul_of_nonneg_left (expect_badLocus_le (r := r) hν) h0]

def symmetricTowerExcess (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  norm2 (genericFiberPoint hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, pairing2 (z i) (genericFiberPoint hM ν ϑ r z σ (ν i))) + chartDegreeWeight hM ν ϑ r z σ

omit [Nonempty ι] in
theorem sample_score_zero_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) : symmetricTowerExcess hM ν ϑ r z σ = 0 := by
  simp [symmetricTowerExcess, genericFiberPoint_of_not_injective hM h, chartDegreeWeight_of_not_injective hM h, normOf_zero, inner_zero_right2]

theorem sample_score_le_sum_gram_gaps (hTheta13 : 0 < ϑ) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    symmetricTowerExcess hM ν ϑ r z σ ≤
      ϑ * ∑ v, (pairing2 (Filtration2.indicator2 (component2 ϑ r z σ v)) (genericFiberPoint hM ν ϑ r z σ (ν (σ v))) -
        𝔼 i, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · have key := norm_sq_add_chartDegreeWeight_le (ϑ := ϑ) (z := z) hM h 0
    have e : (𝔼 i, pairing2 (z i) (genericFiberPoint hM ν ϑ r z σ (ν i))) =
        -(r * ϑ) * (genericFiberPoint hM ν ϑ r z σ 0).mean2 +
          ϑ * ∑ v, 𝔼 i, pairing2 (Filtration2.indicator2 (stepWindow ϑ r (z i) v)) (genericFiberPoint hM ν ϑ r z σ (ν i)) := by
      simp only [gram_eq_sum_of_discrete_bounded (NNReal.coe_pos.2 hTheta13) (hz _), firstMoment_genericFiberPoint hM h, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, expect_sum_comm]
      rfl
    rw [symmetricTowerExcess, e, sum_sub_distrib, mul_sub]
    linarith
  · rw [sample_score_zero_of_not_injective hM h]
    simp [genericFiberPoint_of_not_injective hM h, inner_zero_right2]

theorem expect_sample_score_le (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, symmetricTowerExcess hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => sample_score_le_sum_gram_gaps hM hTheta13 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => expect_sample_gram_gap_le hM hν v) ϑ.2).trans_eq ?_
  simp
  ring

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
