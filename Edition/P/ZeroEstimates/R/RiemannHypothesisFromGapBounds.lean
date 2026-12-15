/- Reading edition
Shows the gap predicates are monotone in δ and derives the Riemann hypothesis from
zero-free strips Re s > 1 − δ or from box kernel gaps for all δ < 1/2.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import P.ZeroEstimates.L.LipschitzLaplaceTransformVanishing
public import P.ZeroEstimates.L.LaplaceTransformHalfPlaneAnalyticity
public import P.ZeroEstimates.E.ExponentialTailFromStepIncrementBound
public import P.ZeroEstimates.I.IntegratedPrimeErrorLaplaceFormula
public import P.ZeroEstimates.P.PrimeLogSeriesAndZetaDerivative
public import P.ZeroEstimates.R.RiemannZetaNonvanishingOnUnitInterval
public import P.ZeroEstimates.R.RiemannZetaRealRayNonvanishing
public import P.ZeroEstimates.A.AnalyticLinearOdeLocalUniqueness
public import P.ZeroEstimates.Z.ZeroFreeStripFromBoxKernelGap

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

theorem HasIntegratedPrimeErrorBound.mono {δ δ' : ℝ} (hδ : δ' ≤ δ) (h : HasIntegratedPrimeErrorBound δ) : HasIntegratedPrimeErrorBound δ' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x ⟨x', hx', hint⟩ hx1
  refine ⟨x', hx', hint.trans ?_⟩
  have h1 : x ^ (-δ) ≤ x ^ (-δ') := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h2 : 0 ≤ x ^ (-δ) := Real.rpow_nonneg (by linarith) _
  calc C * x ^ (-δ) ≤ max C 0 * x ^ (-δ) := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
    _ ≤ max C 0 * x ^ (-δ') := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

theorem riemannHypothesis_of_zero_free_strips
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ s : ℂ, 1 - δ < s.re → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  have right : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
    intro s hs
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · rw [not_le] at h1
      have hDeltaPos2 : 0 < (3 / 2 - s.re) / 2 := by linarith
      have hδ1 : (3 / 2 - s.re) / 2 < 1 / 2 := by linarith
      exact h _ hDeltaPos2 hδ1 s (by linarith)
  intro s hs hsNe _
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hHalfLtRe : 1 / 2 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hn : ∀ n : ℕ, (1 - s) ≠ -n := by
      intro n hn
      have h2 : s = 1 + n := by linear_combination -hn
      have h3 : s.re = 1 + n := by rw [h2]; simp
      have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have hs0 : (1 - s) ≠ 1 := by
      intro h0
      have h2 : s = 0 := by linear_combination -h0
      rw [h2, riemannZeta_zero] at hs
      norm_num at hs
    have hfe := riemannZeta_one_sub hn hs0
    rw [sub_sub_cancel, hs] at hfe
    have hζ := right _ hHalfLtRe
    have hΓ : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hn
    have hCpowNeZero : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h0 => by
        have := h0.1
        norm_num [Real.pi_ne_zero] at this
    have hcos : Complex.cos (π * (1 - s) / 2) ≠ 0 := by
      rw [Ne, Complex.cos_eq_zero_iff]
      rintro ⟨k, hk⟩
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : s = -2 * k := by
        have : (π : ℂ) * (1 - s) = π * (2 * k + 1) := by linear_combination 2 * hk
        have := mul_left_cancel₀ hπ this
        linear_combination -this
      have h3 : s.re = -2 * k := by rw [h2]; simp
      have hKNonneg : 0 ≤ k := by
        by_contra hneg
        rw [not_le] at hneg
        have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        linarith
      rcases hKNonneg.eq_or_lt with hCase | hCase
      · have h4 : s = 0 := by rw [h2, ← hCase]; simp
        rw [h4, riemannZeta_zero] at hs
        norm_num at hs
      · apply hsNe
        refine ⟨(k - 1).toNat, ?_⟩
        rw [h2]
        have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        have h5 : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast this
        rw [h5]
        ring
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    exact absurd hfe.symm (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hCpowNeZero) hΓ) hcos) hζ)
  · exact heq
  · exact absurd hs (right s hgt)

theorem PrimeKernelDifferenceBound.mono {δ δ' : ℝ} (hδ : δ' ≤ δ) (h : PrimeKernelDifferenceBound δ) : PrimeKernelDifferenceBound δ' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with x ⟨x', hx', hS⟩ hx1
  refine ⟨x', hx', fun S hSp => (hS S hSp).trans ?_⟩
  have h1 : x ^ (-δ) ≤ x ^ (-δ') := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h2 : 0 ≤ x ^ (-δ) := Real.rpow_nonneg (by linarith) _
  have h3 : C * x ^ (-δ) ≤ max C 0 * x ^ (-δ') :=
    calc C * x ^ (-δ) ≤ max C 0 * x ^ (-δ) := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
      _ ≤ max C 0 * x ^ (-δ') := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  linarith

theorem riemannHypothesis_of_boxKernelGap (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → PrimeKernelDifferenceBound δ) :
    RiemannHypothesis :=
  riemannHypothesis_of_zero_free_strips fun δ hδ hDeltaLt =>
    riemannZeta_ne_zero_of_boxKernelGap hδ hDeltaLt.le (h δ hδ hDeltaLt)

end ZeroEstimates
