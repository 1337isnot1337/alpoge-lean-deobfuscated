/- Reading edition
Uses a box kernel gap with exponent δ ∈ (0, 1/2] and the logarithmic derivative
decomposition of the Riemann zeta function to establish exponentially weighted
integrability of the smoothed kernel transform around a limiting constant.
-/

module

public import P.ZeroEstimates.Z.ZeroFreeStripFromBoxKernelGap

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem integrable_shifted_smoothedKernel
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (hOneLePairDegree : δ ≤ 1 / 2) (hGap6 : PrimeKernelDifferenceBound δ) :
    ∃ c C' : ℝ, ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => (smoothedKernelTransform t - 4 * c + C' * rexp (-δ * t)) * rexp (-σ * t)) (Ioi 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_on_prime_integral
  have hSumEstimate := primeTransform_zero_re_eq_self hh hR hR' hsum
  have hlim := tendsto_primeIntegral_atTop hh hR hR' hsum
  have hAnalyticAtZero : AnalyticAt ℂ (shiftedPrimeSeriesTransform h R) 0 :=
    analyticAt_primeTransform_re_nonneg hh hR hR' (by simp)
  set A := shiftedPrimeSeriesTransform h R with hA
  set c := (A 0).re with hc
  obtain ⟨lipConst, hLipBound⟩ := lipschitz_on_exp_kernel_sum (a := ![12, -24, 12]) one_two_three_pos hL
  have hLipschitzOn : LipschitzOnWith lipConst smoothedKernelTransform (Ici 0) := hLipBound
  have hTendstoFourC : Tendsto smoothedKernelTransform atTop (𝓝 (4 * c)) := by
    have h1 := tendsto_exp_kernel_sum (a := ![12, -24, 12]) one_two_three_pos hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := exists_increment_bound_of_gap (by linarith) hGap6
  obtain ⟨C', hC'⟩ := eventually_sub_le_exp_of_step_bound hδ (Real.log_pos one_lt_two) hTendstoFourC hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => smoothedKernelTransform t - 4 * c + C' * rexp (-δ * t) with hf
  set laplaceTransform : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-s * t)
    with hDEstimate
  set P : ℂ → ℂ := fun s => 12 * laplaceTransform 1 / (1 - s) - 24 * laplaceTransform 2 / (2 - s) + 12 * laplaceTransform 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have hIntegrandEq : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((smoothedKernelTransform t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have hWeightedLaplaceData : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (smoothedKernelTransform t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨integrableOn_lipschitz_mul_exp_neg hLipschitzOn hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (integrableOn_shifted_laplace_kernel hsδ).const_mul _⟩
  have hComplexIntegrable : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, hPartSecond, hPartThird⟩ := hWeightedLaplaceData s hs
    rw [hIntegrandEq]
    exact (hi1.sub hPartSecond).add hPartThird
  have hLaplaceEqF : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, hPartSecond, hPartThird⟩ := hWeightedLaplaceData s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have hSAddDeltaNeZero : s + δ ≠ 0 := add_delta_ne_zero_of_neg_lt_re (by linarith)
    obtain ⟨h1, h2, h3⟩ := one_two_three_sub_ne_zero hs1
    have hi12 : IntegrableOn (fun t : ℝ => (smoothedKernelTransform t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub hPartSecond
    rw [hIntegrandEq, integral_add hi12 hPartThird, integral_sub hi1 hPartSecond, integral_const_mul,
      integral_const_mul, laplace_smoothed_kernel_transform hL hs hs1, integral_exp_neg_mul_Ioi hs,
      integral_shifted_laplace_kernel hsδ, laplace_transform_eq_num_div (R := R) hsum hs]
    simp only [hF, hP, hq, hDEstimate]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← hSumEstimate]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have hRealIntegrable : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (hComplexIntegrable σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have hFAnalyticOnStrip : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have hSigmaReLtOne : (σ : ℂ).re < 1 := by simpa using hσ1
    have hAAnalyticAtSigma : AnalyticAt ℂ A σ := shifted_transform_analytic_at hh hR hR'
      (by simpa using hσ2) (riemannZeta_real_add_one_ne_zero hσ2)
    have hSigmaAddDeltaNeZero : (σ : ℂ) + δ ≠ 0 := add_delta_ne_zero_of_neg_lt_re (by simpa using hσ)
    rw [hF]
    exact ((((analytic_at_three_pole_kernel hSigmaReLtOne).mul (analytic_at_dslope hAnalyticAtZero hAAnalyticAtSigma)).add
      (analyticAt_const.mul (analytic_at_rational_cubic_denom hSigmaReLtOne))).sub
      (analytic_at_three_pole_sum hSigmaReLtOne)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) hSigmaAddDeltaNeZero)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have hStripResult := laplace_integrable_of_analytic_nonneg (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos hRealIntegrable hFAnalyticOnStrip
    (fun σ hσ hσ1 => (hLaplaceEqF σ (by simpa using hσ) (by simpa using hσ1)).symm)
  exact ⟨c, C', hStripResult⟩

theorem exists_exp_integrable_smoothedKernel {δ : ℝ} (hδ : 0 < δ) (hOneLePairDegree : δ ≤ 1 / 2)
    (h : PrimeKernelDifferenceBound δ) :
    ∃ ℓ : ℝ, ∀ σ < δ,
      IntegrableOn (fun t => |smoothedKernelTransform t - ℓ| * rexp (σ * t)) (Set.Ioi 0) := by
  obtain ⟨g, hg, hsum⟩ := prime_log_series_eq_neg_zeta_log_deriv_sub_analytic
  obtain ⟨R, hR, hR'⟩ := neg_zeta_log_deriv_pole_at_one
  obtain ⟨c, C', hint⟩ := integrable_shifted_smoothedKernel hg hR hR' hsum hδ hOneLePairDegree h
  refine ⟨4 * c, fun σ hσ => ?_⟩
  have h1 := hint (-σ) (by linarith)
  have h2 : IntegrableOn (fun t : ℝ => C' * rexp ((σ - δ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C'
  refine IntegrableOn.congr_fun (Integrable.abs (h1.sub h2)) (fun t _ => ?_) measurableSet_Ioi
  have he : rexp ((σ - δ) * t) = rexp (-δ * t) * rexp (σ * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hWeightedExpDiff : (smoothedKernelTransform t - 4 * c + C' * rexp (-δ * t)) * rexp (-(-σ) * t) -
      C' * (rexp (-δ * t) * rexp (σ * t)) = (smoothedKernelTransform t - 4 * c) * rexp (σ * t) := by
    rw [neg_neg]
    ring
  simp only [Pi.sub_apply]
  rw [he, hWeightedExpDiff, abs_mul, abs_of_pos (Real.exp_pos _)]

end ZeroEstimates
