/- Reading edition
Removes the pole at one from a logarithmically weighted prime series and establishes
analyticity of its regular part and shifted transform away from zeta zeros.
-/

module

public import P.ZeroEstimates.I.IntegratedPrimeErrorLaplaceFormula
public import P.ZeroEstimates.P.PrimeLogSeriesAndZetaDerivative

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

open Set

noncomputable def primeSeriesRegularPart (h R : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 1 then R 1 - h 1 else -deriv riemannZeta w / riemannZeta w - 1 / (w - 1) - h w

noncomputable def shiftedPrimeSeriesTransform (h R : ℂ → ℂ) (s : ℂ) : ℂ :=
  (primeSeriesRegularPart h R (s + 1) - s - 2) / (s + 1) ^ 2

variable {h R : ℂ → ℂ}

theorem regular_part_analytic_at_ne_one (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    {w : ℂ} (hw1 : w ≠ 1) (hReGtHalf : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (primeSeriesRegularPart h R) w := by
  have hEventuallyEq5 : (fun z : ℂ => -(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) - h z)
      =ᶠ[𝓝 w] primeSeriesRegularPart h R := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1] with z hLt
    have hZNeOne : z ≠ 1 := hLt
    simp only [primeSeriesRegularPart, hZNeOne, ↓reduceIte, neg_div]
  refine AnalyticAt.congr ?_ hEventuallyEq5
  have h1 := analytic_at_zeta_log_deriv hw1 hz
  have h2 : AnalyticAt ℂ (fun z : ℂ => 1 / (z - 1)) w :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1)
  exact (h1.neg.sub h2).sub (hh w hReGtHalf)

theorem regular_part_analytic_at_one (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w) :
    AnalyticAt ℂ (primeSeriesRegularPart h R) 1 := by
  have hEventuallyEq5 : (fun w : ℂ => R w - h w) =ᶠ[𝓝 1] primeSeriesRegularPart h R := by
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hR', self_mem_nhdsWithin] with w hw hw1
      have hWNeOne : w ≠ 1 := hw1
      simp only [primeSeriesRegularPart, hWNeOne, ↓reduceIte]
      rw [hw]
      ring
    · simp [primeSeriesRegularPart]
  exact (hR.sub (hh 1 (by norm_num))).congr hEventuallyEq5

theorem regular_part_analytic_at (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {w : ℂ} (hReGtHalf : 1 / 2 < w.re) (hz : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (primeSeriesRegularPart h R) w := by
  by_cases hw1 : w = 1
  · subst hw1
    exact regular_part_analytic_at_one hh hR hR'
  · exact regular_part_analytic_at_ne_one hh hw1 hReGtHalf hz

theorem prime_sum_eq_pole_add_regular_part
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {w : ℂ} (hw : 1 < w.re) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) = 1 / (w - 1) + primeSeriesRegularPart h R w := by
  have hw1 : w ≠ 1 := by
    rintro rfl
    norm_num at hw
  simp only [primeSeriesRegularPart, hw1, ↓reduceIte]
  rw [hsum w hw]
  ring

theorem shifted_transform_analytic_at (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    {s : ℂ} (hReGtHalf : -1 / 2 < s.re) (hz : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ (shiftedPrimeSeriesTransform h R) s := by
  have hHalfLtReAddOne : 1 / 2 < (s + 1).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hs1 : (s + 1) ^ 2 ≠ 0 := by
    refine pow_ne_zero _ fun h0 => ?_
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hQ : AnalyticAt ℂ (fun z : ℂ => primeSeriesRegularPart h R (z + 1)) s :=
    AnalyticAt.comp (g := primeSeriesRegularPart h R) (f := fun z : ℂ => z + 1) (x := s)
      (regular_part_analytic_at hh hR hR' hHalfLtReAddOne hz) (analyticAt_id.add analyticAt_const)
  exact ((hQ.sub analyticAt_id).sub analyticAt_const).div
    ((analyticAt_id.add analyticAt_const).pow 2) hs1

end ZeroEstimates
