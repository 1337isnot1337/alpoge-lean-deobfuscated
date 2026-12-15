/- Reading edition
Proves analytic continuation onto the closed right half-plane, reality at zero, a
divided-difference Laplace identity, and convergence at infinity for an integrated prime
logarithmic sum via logarithmic derivatives of the Riemann zeta function.
-/

module

public import P.ZeroEstimates.L.LipschitzLaplaceTransformVanishing
public import P.ZeroEstimates.L.LaplaceKernelIntegrabilityAndIntegrals
public import P.ZeroEstimates.Z.ZetaLaplaceTransformRealityAtZero

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem analyticAt_primeTransform_re_nonneg (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hs : 0 ≤ s.re) : AnalyticAt ℂ (shiftedPrimeSeriesTransform h R) s :=
  shifted_transform_analytic_at hh hR hR' (by linarith)
    (riemannZeta_ne_zero_of_one_le_re (by simp only [Complex.add_re, Complex.one_re]; linarith))

theorem primeTransform_zero_re_eq_self (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    ((shiftedPrimeSeriesTransform h R 0).re : ℂ) = shiftedPrimeSeriesTransform h R 0 :=
  Complex.ext (by simp) (by simp [laplace_num_im_eq_zero_at_zero hh hR hR' hsum])

theorem dslope_primeTransform_eq_laplace (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {L : NNReal} (hL : LipschitzOnWith L logPrimeErrorPrimitive (Ici 0)) {s : ℂ} (hs : 0 < s.re) :
    dslope (shiftedPrimeSeriesTransform h R) 0 s = ∫ t in Ioi (0 : ℝ),
      ((logPrimeErrorPrimitive t - (shiftedPrimeSeriesTransform h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hi1 := integrableOn_lipschitz_mul_exp_neg hL hs
  have hConstMulIntegrableOn : IntegrableOn (fun t : ℝ => (((shiftedPrimeSeriesTransform h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _
  have hSubMulEq : (fun t : ℝ => ((logPrimeErrorPrimitive t - (shiftedPrimeSeriesTransform h R 0).re : ℝ) : ℂ) *
      Complex.exp (-s * t)) = fun t : ℝ => (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-s * t) -
      (((shiftedPrimeSeriesTransform h R 0).re : ℝ) : ℂ) * Complex.exp (-s * t) := by
    funext t
    push_cast
    ring
  rw [hSubMulEq, integral_sub hi1 hConstMulIntegrableOn, integral_const_mul, laplace_transform_eq_num_div hsum hs,
    integral_exp_neg_mul_Ioi hs, primeTransform_zero_re_eq_self hh hR hR' hsum,
    dslope_of_ne _ hs0, slope_def_module, smul_eq_mul]
  field_simp
  ring

theorem tendsto_primeIntegral_atTop (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w) :
    Tendsto logPrimeErrorPrimitive atTop (𝓝 (shiftedPrimeSeriesTransform h R 0).re) := by
  obtain ⟨L, hL⟩ := exists_lipschitz_on_prime_integral
  have hG : LipschitzOnWith L (fun t => logPrimeErrorPrimitive t - (shiftedPrimeSeriesTransform h R 0).re)
      (Ici 0) := by
    intro x hx y hy
    simpa [edist_sub_right] using hL hx hy
  have hF : ContinuousOn (dslope (shiftedPrimeSeriesTransform h R) 0) {s : ℂ | 0 ≤ s.re} := fun s hs =>
    (analytic_at_dslope (analyticAt_primeTransform_re_nonneg hh hR hR' (by simp))
      (analyticAt_primeTransform_re_nonneg hh hR hR' hs)).continuousAt.continuousWithinAt
  have ht := tendsto_zero_of_laplace_continuousOn hG hF
    (fun s hs => dslope_primeTransform_eq_laplace hh hR hR' hsum hL hs)
  simpa using ht.add_const (shiftedPrimeSeriesTransform h R 0).re

end ZeroEstimates
