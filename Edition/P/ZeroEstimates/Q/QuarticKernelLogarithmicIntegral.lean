/- Reading edition
Rewrites normalized quartic kernel integrals using an exponentially weighted kernel,
bounds its differences, and expresses logarithmically weighted finite sums of differences
as integrals.
-/

module

public import P.ZeroEstimates.Q.QuarticKernelIntegralRepresentation
public import P.ZeroEstimates.L.LogarithmicPrimeSumCalculus

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

noncomputable def weightedKernel (T v : ℝ) : ℝ :=
  cutoff T v * rexp (-v)

noncomputable def logWeightedRampSum (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, Real.log p * max (v - Real.log p) 0

theorem integral_Ioi_translate (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), f u = ∫ v in Ioi a, f (v - a) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-a)) f (Ioi 0)
  have hs : (fun x => x + -a) ⁻¹' Ioi (0 : ℝ) = Ioi a := by
    ext x
    simp [← sub_eq_add_neg]
  rw [hs] at h
  rw [← h]
  simp [sub_eq_add_neg]

theorem quartic_kernel_div_eq_integral {x p L : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hL : L ≤ Real.log x) :
    quarticKernelIntegral (x / p) / x =
      ∫ v in Ioi L, max (v - Real.log p) 0 * weightedKernel (Real.log x) v := by
  have hxp : x / p = rexp (-(Real.log p - Real.log x)) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hp]
  rw [hxp, quartic_integral_eq_cutoff_integral,
    integral_Ioi_translate _ (Real.log x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi hL) (fun v hVMem => by
      have hv' : v ≤ Real.log x := not_lt.1 hVMem.2
      simp [weightedKernel, cutoff_eq_zero_of_le hv'])]
  rw [div_eq_iff hx.ne', ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  have h1 : cutoff 0 (v - Real.log x) = cutoff (Real.log x) v := by
    simp only [cutoff]
    ring_nf
  have h2 : rexp (-(v - Real.log x)) = rexp (-v) * x := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg]
    ring
  simp only [weightedKernel]
  rw [h1, h2]
  ring_nf

theorem weighted_kernel_bounds (T v : ℝ) : 0 ≤ weightedKernel T v ∧ weightedKernel T v ≤ 4 * rexp (-v) := by
  obtain ⟨h0, h4⟩ := cutoff_nonneg_le_four T v
  have he := Real.exp_pos (-v)
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h4 he.le⟩

theorem weighted_kernel_sub_bounds {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ weightedKernel t v - weightedKernel t' v ∧
      weightedKernel t v - weightedKernel t' v ≤ 12 * rexp (t' - v) * rexp (-v) := by
  obtain ⟨h0, h1⟩ := cutoff_diff_nonneg_le h v
  have he := Real.exp_pos (-v)
  simp only [weightedKernel, ← sub_mul]
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h1 he.le⟩

theorem integrableOn_ramp_mul_weighted_kernel (a T : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun v => max (v - a) 0 * weightedKernel T v) (Ioi L) := by
  have hc := continuous_cutoff T
  have hcont : Continuous fun v => max (v - a) 0 * weightedKernel T v := by
    unfold weightedKernel
    fun_prop
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi hL)
  refine (((integrable_on_mul_exp_neg_mul one_pos).const_mul 4).add
    ((integrable_on_exp_neg_mul_ioi one_pos).const_mul (4 * |a|))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := weighted_kernel_bounds T u
  have hu' : (0 : ℝ) < u := hu
  have hm : max (u - a) 0 ≤ u + |a| := max_le (by linarith [neg_abs_le a])
    (by linarith [abs_nonneg a])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) h0)]
  simp only [Pi.add_apply, one_mul]
  calc max (u - a) 0 * weightedKernel T u ≤ (u + |a|) * (4 * rexp (-u)) :=
        mul_le_mul hm h4 h0 (by linarith [abs_nonneg a])
    _ = 4 * (u * rexp (-u)) + 4 * |a| * rexp (-u) := by ring

theorem weighted_kernel_diff_sum_eq_integral {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, Real.log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') =
      ∫ v in Ioi (Real.log x),
        (weightedKernel (Real.log x) v - weightedKernel (Real.log x') v) * logWeightedRampSum S v := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogXLeLogXPrime : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hLogWeightedDiffEq : ∀ p ∈ S, Real.log p *
      (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') =
      ∫ v in Ioi (Real.log x), Real.log p * (max (v - Real.log p) 0 * weightedKernel (Real.log x) v -
        max (v - Real.log p) 0 * weightedKernel (Real.log x') v) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
    rw [quartic_kernel_div_eq_integral hx0 hp0 le_rfl,
      quartic_kernel_div_eq_integral (hx0.trans_le hxx) hp0 hLogXLeLogXPrime, ← integral_sub
        (integrableOn_ramp_mul_weighted_kernel _ _ hL) (integrableOn_ramp_mul_weighted_kernel _ _ hL),
      ← integral_const_mul]
  rw [Finset.sum_congr rfl hLogWeightedDiffEq, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [logWeightedRampSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · intro p _
    exact ((integrableOn_ramp_mul_weighted_kernel _ _ hL).sub
      (integrableOn_ramp_mul_weighted_kernel _ _ hL)).const_mul _

theorem quartic_kernel_div_sub_nonneg {x x' p : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    (hp : 0 < p) :
    0 ≤ quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x' := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hLogXLeLogXPrime : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  rw [quartic_kernel_div_eq_integral hx0 hp le_rfl,
    quartic_kernel_div_eq_integral (hx0.trans_le hxx) hp hLogXLeLogXPrime, ← integral_sub
      (integrableOn_ramp_mul_weighted_kernel _ _ hL) (integrableOn_ramp_mul_weighted_kernel _ _ hL)]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ => ?_
  rw [← mul_sub]
  exact mul_nonneg (le_max_right _ _) (weighted_kernel_sub_bounds hLogXLeLogXPrime v).1

end ZeroEstimates
