/- Reading edition
Converts a shifted q-expansion into a convergent multilinear series on the unit disk to
prove differentiability of the function and uniqueness of its coefficients.
-/

module
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real Filter Topology Function.Periodic
open scoped MatrixGroups Manifold

private lemma summable_norm_coeff_mul_norm_pow {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : hasShiftedQExpansion p A f φ) {t : ℂ} (ht : ‖t‖ < 1) :
    Summable fun n => ‖PowerSeries.coeff n φ‖ * ‖t‖ ^ n := by
  set c : ℝ := (‖t‖ + 1) / 2 with hc
  have hNormNonneg11 : 0 ≤ ‖t‖ := norm_nonneg t
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by rw [hc]; linarith
  have htc : ‖t‖ < c := by rw [hc]; linarith
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  set y : ℝ := -(p : ℝ) * Real.log c / (2 * π) with hy
  have hy0 : 0 < y := by
    have hLogNeg := Real.log_neg hc0 hc1
    rw [hy]
    apply div_pos _ (by positivity)
    nlinarith
  let τ : ℍ := ⟨(y : ℂ) * Complex.I, by simpa using hy0⟩
  have hq : ‖qParam p (τ : ℂ)‖ = c := by
    rw [norm_qParam]
    have hImPos11 : im (τ : ℂ) = y := by simp [τ]
    rw [hImPos11, hy]
    rw [show -2 * π * (-(p : ℝ) * Real.log c / (2 * π)) / p = Real.log c by
      field_simp]
    exact Real.exp_log hc0
  have hlim : Tendsto (fun n => ‖PowerSeries.coeff n φ‖ * c ^ n) atTop (𝓝 0) := by
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (h τ).summable.tendsto_atTop_zero
    simpa only [norm_mul, norm_pow, hq] using h0
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (div_nonneg hNormNonneg11 hc0.le) ((div_lt_one hc0).mpr htc)) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖PowerSeries.coeff n φ‖ * ‖t‖ ^ n
      = (‖PowerSeries.coeff n φ‖ * c ^ n) * (‖t‖ / c) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hc0.ne']
    _ ≤ 1 * (‖t‖ / c) ^ n := by gcongr
    _ = (‖t‖ / c) ^ n := one_mul _

private noncomputable def coeffMultilinearSeries (φ : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n => PowerSeries.coeff n φ

private lemma one_le_coeff_series_radius {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : hasShiftedQExpansion p A f φ) : 1 ≤ (coeffMultilinearSeries φ).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine (coeffMultilinearSeries φ).le_radius_of_summable_norm ?_
  have hr1 : ‖((r : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    exact_mod_cast hr
  have hs := summable_norm_coeff_mul_norm_pow hp h hr1
  rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq] at hs
  simpa only [coeffMultilinearSeries, FormalMultilinearSeries.ofScalars_norm] using hs

private lemma has_fpower_series_on_unit_ball {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hp : 0 < p) (h : hasShiftedQExpansion p A f φ) :
    HasFPowerSeriesOnBall (coeffMultilinearSeries φ).sum (coeffMultilinearSeries φ) 0 1 :=
  ((coeffMultilinearSeries φ).hasFPowerSeriesOnBall
    (lt_of_lt_of_le zero_lt_one (one_le_coeff_series_radius hp h))).mono zero_lt_one
    (one_le_coeff_series_radius hp h)

private lemma coeff_series_sum_q_param {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : hasShiftedQExpansion p A f φ) (τ : ℍ) :
    (coeffMultilinearSeries φ).sum (qParam p (τ : ℂ)) = qParam p (τ : ℂ) ^ A * f τ := by
  have e : (coeffMultilinearSeries φ).sum (qParam p (τ : ℂ)) =
      ∑' n, PowerSeries.coeff n φ • qParam p (τ : ℂ) ^ n :=
    FormalMultilinearSeries.ofScalars_sum_eq _ _
  rw [e]
  simp only [smul_eq_mul]
  exact (h τ).tsum_eq

theorem hasShiftedQExpansion.mdifferentiable2 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ} (hp : 0 < p)
    (h : hasShiftedQExpansion p A f φ) : MDiff f := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hg := (has_fpower_series_on_unit_ball hp h).differentiableOn
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hF : DifferentiableOn ℂ
      (fun z => (coeffMultilinearSeries φ).sum (qParam p z) / qParam p z ^ A) {z | 0 < z.im} := by
    intro z hz
    have hmem : qParam (p : ℝ) z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
      exact norm_qParam_lt_one hp' hz
    have hSumDiffAt : DifferentiableAt ℂ (coeffMultilinearSeries φ).sum (qParam (p : ℝ) z) :=
      (hg _ hmem).differentiableAt (Metric.isOpen_eball.mem_nhds hmem)
    exact ((hSumDiffAt.comp z (hq z)).div ((hq z).pow A)
      (pow_ne_zero _ (qParam_ne_zero z))).differentiableWithinAt
  refine hF.congr fun z hz => ?_
  have hz' : 0 < z.im := hz
  have e := coeff_series_sum_q_param h ⟨z, hz'⟩
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz']
  rw [eq_div_iff (pow_ne_zero _ (qParam_ne_zero _))]
  rw [mul_comm]
  exact e.symm

theorem hasShiftedQExpansion.unique2 {p A : ℕ} {f : ℍ → ℂ} {φ ψ : PowerSeries ℂ} (hp : 0 < p)
    (hφ : hasShiftedQExpansion p A f φ) (hψ : hasShiftedQExpansion p A f ψ) : φ = ψ := by
  have h1 := has_fpower_series_on_unit_ball hp hφ
  have h2 := has_fpower_series_on_unit_ball hp hψ
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hSumEqOnDisk : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → (coeffMultilinearSeries φ).sum t = (coeffMultilinearSeries ψ).sum t := by
    intro t hNormNonneg11 htLtOne
    have hImPos11 : 0 < (invQParam (p : ℝ) t).im := by
      rw [im_invQParam]
      have hLogNeg : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.mpr hNormNonneg11) htLtOne
      have : -(p : ℝ) / (2 * π) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      nlinarith
    have hq : qParam (p : ℝ) (invQParam (p : ℝ) t) = t := qParam_right_inv hp'.ne' hNormNonneg11
    have e1 := coeff_series_sum_q_param hφ ⟨_, hImPos11⟩
    have e2 := coeff_series_sum_q_param hψ ⟨_, hImPos11⟩
    simp only [hq] at e1 e2
    rw [e1, e2]
  have hSumCongr : (coeffMultilinearSeries φ).sum =ᶠ[𝓝[≠] 0] (coeffMultilinearSeries ψ).sum := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with t ht htLtOne
    exact hSumEqOnDisk t ht (by simpa using htLtOne)
  have h0 : (coeffMultilinearSeries φ).sum 0 = (coeffMultilinearSeries ψ).sum 0 :=
    tendsto_nhds_unique
      ((h1.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hSumCongr)
      (h2.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hEventuallyEq := eventuallyEq_nhds_of_eventuallyEq_nhdsNE hSumCongr h0
  have hSeriesEq2 : coeffMultilinearSeries φ = coeffMultilinearSeries ψ :=
    (h1.hasFPowerSeriesAt.congr hEventuallyEq).eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hc := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hSeriesEq2
  ext n
  exact congr_fun hc n

end ArithmeticResults
