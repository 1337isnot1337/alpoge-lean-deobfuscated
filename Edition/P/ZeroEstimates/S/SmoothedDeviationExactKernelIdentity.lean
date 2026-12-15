/- Reading edition
Rewrites prime sums over natural numbers, integrates a difference of exponentially
weighted cutoffs against the log-weighted prime sum, and obtains an exact quartic-kernel
formula for smoothed deviation increments.
-/

module

public import P.ZeroEstimates.E.ExponentialKernelIntegrationByParts
public import P.ZeroEstimates.P.PrimeLogExcessAndKernelTailBounds

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem tsum_primes_eq_tsum_ite_prime (f : ℕ → ℝ) :
    ∑' p : Nat.Primes, f p = ∑' n : ℕ, if n.Prime then f n else 0 := by
  rw [show (∑' n : ℕ, if n.Prime then f n else 0) = ∑' n : ℕ, {p : ℕ | p.Prime}.indicator f n from
    tsum_congr fun n => by simp [Set.indicator_apply]]
  exact tsum_subtype {p : ℕ | p.Prime} f

theorem integral_cutoff_diff_primeSum {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x), (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) *
        logWeightedPrimeSum a (rexp v) =
      ∑' p : Nat.Primes, a p * Real.log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogXLeLogXPrime2 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  set t := Real.log x with htDef
  set t' := Real.log x' with htPrimeDef
  set F : ℕ → ℝ → ℝ := fun n v => if n.Prime then a n * Real.log n *
    (max (v - Real.log n) 0 * weightedKernel t v - max (v - Real.log n) 0 * weightedKernel t' v) else 0
    with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi t)) := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      exact ((integrableOn_ramp_mul_weighted_kernel _ t ht).sub
        (integrableOn_ramp_mul_weighted_kernel _ t' ht)).const_mul _
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have hIntegralFEq : ∀ n, ∫ v in Ioi t, F n v = if n.Prime then a n * Real.log n *
      (quarticKernelIntegral (x / n) / x - quarticKernelIntegral (x' / n) / x') else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have hNCastPos : (0 : ℝ) < n := by exact_mod_cast hn.pos
      rw [integral_const_mul, integral_sub (integrableOn_ramp_mul_weighted_kernel _ t ht)
        (integrableOn_ramp_mul_weighted_kernel _ t' ht), ← quartic_kernel_div_eq_integral hx0 hNCastPos
        le_rfl, ← quartic_kernel_div_eq_integral (hx0.trans_le hxx) hNCastPos hLogXLeLogXPrime2]
    · simp [hF, hn]
  have hFNonneg : ∀ n v, 0 ≤ F n v := by
    intro n v
    simp only [hF]
    split_ifs with hn
    · refine mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) ?_
      rw [← mul_sub]
      exact mul_nonneg (le_max_right _ _) (weighted_kernel_sub_bounds hLogXLeLogXPrime2 v).1
    · exact le_rfl
  have hW : IntegrableOn (fun v => (weightedKernel t v - weightedKernel t' v) *
      logWeightedPrimeSum a (rexp v)) (Ioi t) :=
    integrable_on_kernel_diff_mul hx hxx (continuous_log_weighted_prime_sum_exp a)
      (log_weighted_prime_sum_exp_nonneg ha)
      (fun v => (log_weighted_prime_sum_exp_le_one ha' v).trans (prime_log_sum_exp_le_log_four_mul_exp v))
  have hPartialSumFLe : ∀ N v, ∑ n ∈ Finset.range N, F n v ≤
      (weightedKernel t v - weightedKernel t' v) * logWeightedPrimeSum a (rexp v) := by
    intro N v
    obtain ⟨K, hK⟩ := exists_nat_gt (rexp v)
    have hK' : rexp v < (max K N : ℕ) + 1 := by
      have : (K : ℝ) ≤ (max K N : ℕ) := by exact_mod_cast le_max_left K N
      linarith
    rw [log_weighted_prime_sum_exp_eq a hK', Finset.mul_sum]
    have hsub : (Finset.range N).filter Nat.Prime ⊆ primesUpTo2 (max K N) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [primesUpTo2, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hn.2.pos, (hn.1.le.trans (le_max_right K N))⟩, hn.2⟩
    calc ∑ n ∈ Finset.range N, F n v
        = ∑ n ∈ (Finset.range N).filter Nat.Prime, (weightedKernel t v - weightedKernel t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [hF]
          split_ifs
          · ring
          · rfl
      _ ≤ ∑ n ∈ primesUpTo2 (max K N), (weightedKernel t v - weightedKernel t' v) *
            (a n * Real.log n * max (v - Real.log n) 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
            mul_nonneg (weighted_kernel_sub_bounds hLogXLeLogXPrime2 v).1
              (mul_nonneg (mul_nonneg (ha n) (Real.log_natCast_nonneg n)) (le_max_right _ _))
  have hIntegralsSummable : Summable fun n => ∫ v in Ioi t, F n v := by
    refine summable_of_sum_range_le (c := ∫ v in Ioi t, (weightedKernel t v - weightedKernel t' v) *
      logWeightedPrimeSum a (rexp v)) (fun n => setIntegral_nonneg measurableSet_Ioi
        fun v _ => hFNonneg n v) fun N => ?_
    rw [← integral_finsetSum _ fun n _ => hint n]
    exact setIntegral_mono_on (integrable_finsetSum _ fun n _ => hint n) hW measurableSet_Ioi
      fun v _ => hPartialSumFLe N v
  have hnorm : ∀ n, ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) = ∫ v in Ioi t, F n v := fun n =>
    integral_congr_ae (Eventually.of_forall fun v => Real.norm_of_nonneg (hFNonneg n v))
  have hsum : Summable fun n => ∫ v, ‖F n v‖ ∂(volume.restrict (Ioi t)) := by
    simp_rw [hnorm]
    exact hIntegralsSummable
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have hTsumFEq : ∀ v, ∑' n, F n v =
      (weightedKernel t v - weightedKernel t' v) * logWeightedPrimeSum a (rexp v) := by
    intro v
    obtain ⟨N, hN⟩ := exists_nat_gt (rexp v)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n v = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : v < Real.log n := by
          rw [Real.lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith)]
        ring
      · rfl
    rw [tsum_eq_sum hz, log_weighted_prime_sum_exp_eq a (N := N) (by linarith), Finset.mul_sum,
      primesUpTo2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    split_ifs
    · ring
    · ring
  calc ∫ v in Ioi t, (weightedKernel t v - weightedKernel t' v) * logWeightedPrimeSum a (rexp v)
      = ∫ v in Ioi t, ∑' n, F n v := by simp_rw [hTsumFEq]
    _ = ∑' n, ∫ v in Ioi t, F n v := hex.symm
    _ = ∑' n : ℕ, if n.Prime then a n * Real.log n *
          (quarticKernelIntegral (x / n) / x - quarticKernelIntegral (x' / n) / x') else 0 :=
        tsum_congr hIntegralFEq
    _ = _ := (tsum_primes_eq_tsum_ite_prime fun n => a n * Real.log n *
          (quarticKernelIntegral (x / n) / x - quarticKernelIntegral (x' / n) / x')).symm

theorem smoothedDeviation_sub_eq_primeSum {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    smoothedDeviation a α (Real.log x') - smoothedDeviation a α (Real.log x) =
      (∑' p : Nat.Primes, a p * Real.log p *
          (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x')) -
        4 * α * Real.log (x' / x) := by
  have hx0 : 0 < x := by linarith
  have ht : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogXLeLogXPrime2 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hWeightedContinuous : Continuous fun v => logWeightedPrimeSum a (rexp v) * rexp (-v) :=
    (continuous_log_weighted_prime_sum_exp a).mul (continuous_exp.comp continuous_neg)
  have hWeightedAbsLeTwo : ∀ v, |logWeightedPrimeSum a (rexp v) * rexp (-v)| ≤ 2 := fun v => by
    simpa using abs_norm_prime_sum_sub_le_two ha ha' le_rfl zero_le_one v
  have hWeightedIntegrable : IntegrableOn (fun v => logWeightedPrimeSum a (rexp v) * rexp (-v) *
      (cutoff (Real.log x) v - cutoff (Real.log x') v)) (Ioi 0) :=
    ((integrableOn_mul_four_sub_cutoff hWeightedContinuous hWeightedAbsLeTwo (Real.log x') 0).sub
      (integrableOn_mul_four_sub_cutoff hWeightedContinuous hWeightedAbsLeTwo (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hScaledDiffIntegrable : IntegrableOn (fun v => α * (cutoff (Real.log x) v - cutoff (Real.log x') v))
      (Ioi 0) :=
    ((integrableOn_mul_four_sub_cutoff (continuous_const (y := α)) (M := |α|)
      (fun _ => le_rfl) (Real.log x') 0).sub (integrableOn_mul_four_sub_cutoff
        (continuous_const (y := α)) (M := |α|) (fun _ => le_rfl) (Real.log x) 0)).congr_fun
      (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hWeightedIntegral : ∫ v in Ioi 0, logWeightedPrimeSum a (rexp v) * rexp (-v) *
      (cutoff (Real.log x) v - cutoff (Real.log x') v) =
      ∫ v in Ioi (Real.log x), (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) *
        logWeightedPrimeSum a (rexp v) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union
      (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := Real.log x)) measurableSet_Ioi
      (hWeightedIntegrable.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_left))
      (hWeightedIntegrable.mono_set (Ioc_union_Ioi_eq_Ioi ht ▸ subset_union_right))]
    have hI : ∫ v in Ioc 0 (Real.log x), logWeightedPrimeSum a (rexp v) * rexp (-v) *
        (cutoff (Real.log x) v - cutoff (Real.log x') v) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun v hVMemIoc => by
        rw [cutoff_eq_zero_of_le hVMemIoc.2, cutoff_eq_zero_of_le (hVMemIoc.2.trans hLogXLeLogXPrime2), sub_zero, mul_zero]]
      exact integral_zero _ _
    rw [hI, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [weightedKernel]
    ring
  unfold smoothedDeviation
  rw [smooth_sub_eq_integral_cutoff_diff (lipschitz_integrated_deviation ha ha' hα hα')
    (has_deriv_at_integrated_deviation a α) (continuous_norm_prime_sum_sub a α)
    (abs_norm_prime_sum_sub_le_two ha ha' hα hα') ht hLogXLeLogXPrime2]
  have hsplit : ∫ v in Ioi 0, (logWeightedPrimeSum a (rexp v) * rexp (-v) - α) *
      (cutoff (Real.log x) v - cutoff (Real.log x') v) =
      (∫ v in Ioi 0, logWeightedPrimeSum a (rexp v) * rexp (-v) *
        (cutoff (Real.log x) v - cutoff (Real.log x') v)) -
      ∫ v in Ioi 0, α * (cutoff (Real.log x) v - cutoff (Real.log x') v) := by
    rw [← integral_sub hWeightedIntegrable hScaledDiffIntegrable]
    congr 1
    funext v
    ring
  rw [hsplit, integral_const_mul, integral_cutoff_sub_eq_four_mul ht hLogXLeLogXPrime2, hWeightedIntegral,
    integral_cutoff_diff_primeSum ha ha' hx hxx, Real.log_div (by linarith) hx0.ne']
  ring

end ZeroEstimates
