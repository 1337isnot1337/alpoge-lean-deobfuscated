/- Reading edition
Applies integration by parts to an exponential smoothing kernel on Lipschitz
differentiable functions with bounded continuous derivative, expressing increments as
integrals against cutoff differences and evaluating the cutoff-difference integral.
-/

module

public import P.ZeroEstimates.E.ExponentialCutoffTailIntegrals

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set CompletedL

variable {D g : ℝ → ℝ} {L : NNReal} {M : ℝ}

theorem smooth_eq_add_integral_deriv_shift (hDL : LipschitzWith L D)
    (hD : ∀ v, HasDerivAt D (g v) v) (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) (t : ℝ) :
    expKernelSumTransform ![12, -24, 12] ![1, 2, 3] D t =
      4 * D t + ∫ u in Ioi 0, g (t + u) * (4 - cutoff 0 u) := by
  have hk : expKernelSumTransform ![12, -24, 12] ![1, 2, 3] D t =
      ∫ u in Ioi 0, D (t + u) * cutoffDeriv 0 u := by
    unfold expKernelSumTransform
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [exp_sum_eq_cutoff_deriv_zero (le_of_lt hu), mul_comm]
  rw [hk]
  have hMNonneg : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hDShiftCont : Continuous fun x => D (t + x) := hDL.continuous.comp (continuous_const.add continuous_id)
  have hAbsDShiftLe : ∀ u, 0 ≤ u → |D (t + u)| ≤ |D t| + L * u := fun u hu => by
    have h1 := hDL.dist_le_mul (t + u) t
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hu] at h1
    have h2 := abs_sub_abs_le_abs_sub (D (t + u)) (D t)
    linarith
  have hcR : ∀ u, |cutoff 0 u - 4| ≤ 12 * rexp (-u) := fun u => by
    have h := abs_four_sub_cutoff_le_exp 0 u
    rwa [abs_sub_comm, zero_sub] at h
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => D (t + x)) (g (t + x)) x := fun x _ =>
    (hD (t + x)).comp_const_add t x
  have hWitness : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => cutoff 0 x - 4) (cutoffDeriv 0 x) x :=
    fun x _ => (hasDerivAt_cutoff 0 x).sub_const 4
  have huv' : IntegrableOn ((fun x => D (t + x)) * cutoffDeriv 0) (Ioi 0) := by
    refine integrableOn_Ioi_of_linear_exp_bound (A := 12 * |D t|) (B := 12 * L) (ρ := 1) one_pos
      (by positivity) (hDShiftCont.mul (continuous_cutoffDeriv 0)).aestronglyMeasurable ?_
    intro v hWitness
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := cutoffDeriv_nonneg_le 0 v
    rw [abs_of_nonneg h0]
    rw [zero_sub] at h1
    calc |D (t + v)| * cutoffDeriv 0 v ≤ (|D t| + L * v) * (12 * rexp (-v)) :=
          mul_le_mul (hAbsDShiftLe v hWitness.le) h1 h0 (by positivity)
      _ = (12 * |D t| + 12 * L * v) * rexp (-1 * v) := by rw [neg_one_mul]; ring
  have hgShiftCont : Continuous fun x => g (t + x) := hg.comp (continuous_const.add continuous_id)
  have hu'v : IntegrableOn ((fun x => g (t + x)) * fun x => cutoff 0 x - 4) (Ioi 0) := by
    refine integrableOn_Ioi_of_linear_exp_bound (A := 12 * M) (B := 0) (ρ := 1) one_pos le_rfl
      (hgShiftCont.mul ((continuous_cutoff 0).sub continuous_const)).aestronglyMeasurable ?_
    intro v _
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g (t + v)| * |cutoff 0 v - 4| ≤ M * (12 * rexp (-v)) :=
          mul_le_mul (hM _) (hcR v) (abs_nonneg _) hMNonneg
      _ = (12 * M + 0 * v) * rexp (-1 * v) := by rw [neg_one_mul]; ring
  have h_zero : Tendsto ((fun x => D (t + x)) * fun x => cutoff 0 x - 4) (𝓝[>] 0)
      (𝓝 (D t * (0 - 4))) := by
    have hc : Continuous ((fun x => D (t + x)) * fun x => cutoff 0 x - 4) :=
      hDShiftCont.mul ((continuous_cutoff 0).sub continuous_const)
    have h := hc.tendsto 0
    have h0 : cutoff 0 0 = 0 := cutoff_eq_zero_of_le le_rfl
    simp only [Pi.mul_apply, add_zero, h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto ((fun x => D (t + x)) * fun x => cutoff 0 x - 4) atTop (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ => (|D t| + L * x) * (12 * rexp (-x))) atTop (𝓝 0) := by
      have e0 := Real.tendsto_exp_neg_atTop_nhds_zero
      have e1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h := (e0.const_mul (12 * |D t|)).add (e1.const_mul (12 * (L : ℝ)))
      simp only [mul_zero, add_zero, pow_one] at h
      exact h.congr fun x => by ring
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hAbsDShiftLe x hx) (hcR x) (abs_nonneg _) (by positivity)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hWitness huv' hu'v h_zero h_infty
  beta_reduce at h
  rw [h]
  have hneg : ∫ u in Ioi (0 : ℝ), g (t + u) * (4 - cutoff 0 u) =
      -∫ u in Ioi (0 : ℝ), g (t + u) * (cutoff 0 u - 4) := by
    rw [← integral_neg]
    congr 1
    funext u
    ring
  rw [hneg]
  ring

theorem smooth_eq_zero_add_integral_cutoff (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    expKernelSumTransform ![12, -24, 12] ![1, 2, 3] D t =
      4 * D 0 + ∫ v in Ioi 0, g v * (4 - cutoff t v) := by
  rw [smooth_eq_add_integral_deriv_shift hDL hD hg hM t, integral_mul_four_sub_cutoff_split hg hM ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x) (hg.intervalIntegrable 0 t)]
  ring

theorem smooth_sub_eq_integral_cutoff_diff (hDL : LipschitzWith L D) (hD : ∀ v, HasDerivAt D (g v) v)
    (hg : Continuous g) (hM : ∀ v, |g v| ≤ M) {t t' : ℝ} (ht : 0 ≤ t) (hLogXLeLogXPrime2 : t ≤ t') :
    expKernelSumTransform ![12, -24, 12] ![1, 2, 3] D t' - expKernelSumTransform ![12, -24, 12] ![1, 2, 3] D t =
      ∫ v in Ioi 0, g v * (cutoff t v - cutoff t' v) := by
  rw [smooth_eq_zero_add_integral_cutoff hDL hD hg hM (ht.trans hLogXLeLogXPrime2), smooth_eq_zero_add_integral_cutoff hDL hD hg hM ht,
    add_sub_add_left_eq_sub, ← integral_sub (integrableOn_mul_four_sub_cutoff hg hM t' 0)
      (integrableOn_mul_four_sub_cutoff hg hM t 0)]
  congr 1
  funext v
  ring

theorem integral_cutoff_sub_eq_four_mul {t t' : ℝ} (ht : 0 ≤ t) (hLogXLeLogXPrime2 : t ≤ t') :
    ∫ v in Ioi 0, (cutoff t v - cutoff t' v) = 4 * (t' - t) := by
  have h1 : ∀ v, |(fun _ : ℝ => (1 : ℝ)) v| ≤ 1 := fun v => by simp
  have hc : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have e := fun T (hT : 0 ≤ T) => integral_mul_four_sub_cutoff_split hc h1 hT
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at e
  have hi := fun T => integrableOn_mul_four_sub_cutoff hc h1 T 0
  simp only [one_mul] at hi
  calc ∫ v in Ioi 0, (cutoff t v - cutoff t' v)
      = ∫ v in Ioi 0, ((4 - cutoff t' v) - (4 - cutoff t v)) := by
        congr 1
        funext v
        ring
    _ = (∫ v in Ioi 0, (4 - cutoff t' v)) - ∫ v in Ioi 0, (4 - cutoff t v) :=
        integral_sub (hi t') (hi t)
    _ = 4 * (t' - t) := by
        rw [e t' (ht.trans hLogXLeLogXPrime2), e t ht]
        ring

end ZeroEstimates
