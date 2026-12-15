/- Reading edition
Proves nonnegativity, continuity, and prime-sum domination for a finite logarithmic excess
sum, then establishes pointwise, integrability, and tail integral bounds for an
exponentially weighted kernel difference against exponentially bounded functions.
-/

module

public import P.ZeroEstimates.Q.QuarticKernelLogarithmicIntegral

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem log_excess_sum_nonneg (S : Finset ℕ) (v : ℝ) : 0 ≤ logWeightedRampSum S v :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _)

theorem continuous_log_excess_sum (S : Finset ℕ) : Continuous (logWeightedRampSum S) := by
  unfold logWeightedRampSum
  exact continuous_finsetSum _ fun p _ => by fun_prop

theorem log_excess_sum_le_prime_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℝ) :
    logWeightedRampSum S v ≤ logWeightedPrimeSum2 (rexp v) := by
  have hN : rexp v < (max (S.sup id) ⌈rexp v⌉₊ : ℕ) + 1 := by
    have h1 := Nat.le_ceil (rexp v)
    have h2 : (⌈rexp v⌉₊ : ℝ) ≤ (max (S.sup id) ⌈rexp v⌉₊ : ℕ) := by
      exact_mod_cast le_max_right _ _
    linarith
  rw [prime_log_sum_exp_eq_ramp_sum hN]
  unfold logWeightedRampSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _))
  simp only [primesUpTo2, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(hS p hp).pos, (Finset.le_sup (f := id) hp).trans (le_max_left _ _)⟩, hS p hp⟩

theorem kernel_diff_mul_le_exp_neg {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ} {v : ℝ}
    (hg0 : 0 ≤ g v) (hg : g v ≤ Real.log 4 * rexp v) :
    (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' * rexp (-v) := by
  have hx0 : 0 < x := by linarith
  have hxPrimePos : 0 < x' := by linarith
  have hLogXLeLogXPrime : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  obtain ⟨_, hDiffUpper⟩ := weighted_kernel_sub_bounds hLogXLeLogXPrime v
  have hExpNegMulExp : rexp (-v) * rexp v = 1 := by rw [← Real.exp_add]; simp
  calc (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * g v
      ≤ (12 * rexp (Real.log x' - v) * rexp (-v)) * (Real.log 4 * rexp v) :=
        mul_le_mul hDiffUpper hg hg0 (by positivity)
    _ = 12 * Real.log 4 * x' * rexp (-v) := by
      rw [Real.exp_sub, Real.exp_log hxPrimePos, div_eq_mul_inv, ← Real.exp_neg]
      linear_combination (12 * Real.log 4 * x' * rexp (-v)) * hExpNegMulExp

theorem integrable_on_kernel_diff_mul {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ}
    (hGCont : Continuous g) (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v) :
    IntegrableOn (fun v => (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * g v)
      (Ioi (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hLogXLeLogXPrime : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h1 := continuous_cutoff (Real.log x)
  have h2 := continuous_cutoff (Real.log x')
  have hcont : Continuous fun v =>
      (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * g v := by
    unfold weightedKernel
    fun_prop
  have hE : IntegrableOn (fun v => 12 * Real.log 4 * x' * rexp (-v)) (Ioi (Real.log x)) := by
    have h := (exp_neg_integrableOn_Ioi (Real.log x) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  refine hE.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  obtain ⟨hDiffNonneg, _⟩ := weighted_kernel_sub_bounds hLogXLeLogXPrime v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hDiffNonneg (hg0 v))]
  exact kernel_diff_mul_le_exp_neg hx hxx (hg0 v) (hg v)

theorem integral_kernel_diff_mul_le_div {x x' Z : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') (hDataZ : 1 ≤ Z)
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v)
    (hGZero6 : ∀ v, v ≤ Real.log Z → g v = 0) :
    ∫ v in Ioi (Real.log x), (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' / Z := by
  have hx0 : 0 < x := by linarith
  have hLogXLeLogXPrime : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hc : 0 ≤ 12 * Real.log 4 * x' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have : 0 < x' := by linarith
    positivity
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ → ℝ,
      B = Set.indicator (Ioi (Real.log Z)) fun v => 12 * Real.log 4 * x' * rexp (-v) := ⟨_, rfl⟩
  have hBi : Integrable B := by
    rw [hBDef]
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    have h := (exp_neg_integrableOn_Ioi (Real.log Z) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  have hB : ∫ v, B v = 12 * Real.log 4 * x' / Z := by
    rw [hBDef, integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi,
      Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
  have hDiffMulGLeB : ∀ v, (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * g v ≤ B v := by
    intro v
    by_cases hWitness : Real.log Z < v
    · rw [hBDef, Set.indicator_of_mem (Set.mem_Ioi.2 hWitness)]
      exact kernel_diff_mul_le_exp_neg hx hxx (hg0 v) (hg v)
    · rw [hGZero6 v (not_lt.1 hWitness), mul_zero, hBDef, Set.indicator_of_notMem (fun h => hWitness (Set.mem_Ioi.1 h))]
  have hB0 : ∀ v, 0 ≤ B v := fun v => by
    rw [hBDef]
    exact Set.indicator_nonneg (fun v _ => mul_nonneg hc (Real.exp_pos _).le) v
  calc ∫ v in Ioi (Real.log x), (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * g v
      ≤ ∫ v in Ioi (Real.log x), B v :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => mul_nonneg (weighted_kernel_sub_bounds hLogXLeLogXPrime v).1 (hg0 v))
          hBi.integrableOn (Eventually.of_forall hDiffMulGLeB)
    _ ≤ ∫ v, B v := setIntegral_le_integral hBi (Eventually.of_forall hB0)
    _ = 12 * Real.log 4 * x' / Z := hB

end ZeroEstimates
