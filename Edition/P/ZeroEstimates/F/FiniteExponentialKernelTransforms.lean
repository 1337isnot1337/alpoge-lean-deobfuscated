/- Reading edition
Defines integration against a finite sum of decaying exponential kernels, proves Lipschitz
continuity and a limit formula, and computes the resulting Laplace transform.
-/

module

public import P.ZeroEstimates.E.ExponentialTailLaplaceTransform

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology CompletedL

noncomputable def expKernelSumTransform {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem exp_kernel_sum_eq_clamp_nonneg {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expKernelSumTransform a r D t = expKernelSumTransform a r (fun v => D (max v 0)) t := by
  unfold expKernelSumTransform
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

theorem exp_kernel_sum_eq_sum_transforms {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    expKernelSumTransform a r D t = ∑ k, a k * exponentialTail2 (r k) D t := by
  unfold expKernelSumTransform exponentialTail2
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using (integrableOn_exponential_tail_kernel hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

theorem lipschitz_on_exp_kernel_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (expKernelSumTransform a r D) (Set.Ici 0) := by
  have hL := lipschitz_max_zero_extension hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨Real.toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' => ?_⟩
  rw [Real.coe_toNNReal _ hK, exp_kernel_sum_eq_clamp_nonneg a r D ht, exp_kernel_sum_eq_clamp_nonneg a r D ht',
    exp_kernel_sum_eq_sum_transforms hr hL ht, exp_kernel_sum_eq_sum_transforms hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact dist_exponential_tail_le hL (hr k) ht ht'

theorem tendsto_exp_kernel_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (expKernelSumTransform a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := lipschitz_max_zero_extension hD
  have hc' : Tendsto (fun v => D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v hvNonneg => by simp only [max_eq_left hvNonneg])
  have hlim := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_exponential_tail_atTop hL (hr k) hc').const_mul (a k)
  have hMulSumDiv : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hMulSumDiv]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [exp_kernel_sum_eq_clamp_nonneg a r D ht, exp_kernel_sum_eq_sum_transforms hr hL ht]

theorem laplace_exp_kernel_sum {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (expKernelSumTransform a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := lipschitz_max_zero_extension hD
  have hLaplaceD : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      simp only [max_eq_left ht'.le]
  have hIntegrandEq : ∀ t ∈ Set.Ioi (0 : ℝ), (expKernelSumTransform a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((exponentialTail2 (r k) (fun v => D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    rw [exp_kernel_sum_eq_clamp_nonneg a r D ht'.le, exp_kernel_sum_eq_sum_transforms hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hIntegrandEq, integral_finsetSum _ fun k _ =>
    (integrableOn_exponential_tail_cexp hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, laplace_exponential_tail_eq hL (hr k) hs (hsr k), hLaplaceD s, hLaplaceD (r k)]
  ring

end ZeroEstimates
