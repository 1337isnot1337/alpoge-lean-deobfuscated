/- Reading edition
Shows a uniform constant exists such that the integral of Re(1/(s−1)) weighted by squared
truncated Fourier sums is bounded below by minus that constant times the L² mass.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.Zeta.P.PlancherelBoundViaGaussians
public import P.Zeta.C.CompactSupportIntegrabilityAndPoleBounds
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem real_kernel_integral_lower_bound : ∃ C : ℝ, ∀ (T δ : ℝ) (F : G → ℝ → ℝ), 0 < T → 0 < δ → δ ≤ 1 / 4 →
    IsBoundedVariationSupported T F →
      -(C * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
        ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 / Fintype.card G := by
  refine ⟨8 * Real.pi, fun T δ F hT hδ hDeltaSpec hF => ?_⟩
  have hz : ∀ τ u, u ∉ Set.Icc 0 T → F τ u = 0 := fun τ => (hF τ).2.2
  have hFBounded : ∀ τ, ∃ M, ∀ u, |F τ u| ≤ M := fun τ =>
    AnalyticIntegrals.exists_abs_le_of_boundedVariationOn hT.le (hF τ).2.1 (hz τ)
  choose M hM using hFBounded
  have hFAndSqIntegrable : ∀ τ, Integrable (F τ) ∧ Integrable fun u => F τ u ^ 2 := fun τ =>
    AnalyticIntegrals.integrable_and_sq_of_bounded_support (hF τ).1 (hM τ) (hz τ)
  have hSumMeasurable : Measurable fun u => ∑ τ : G, F τ u :=
    Finset.measurable_sum Finset.univ fun τ _ => (hF τ).1
  have hAbsSumLeSumM : ∀ u, |∑ τ : G, F τ u| ≤ ∑ τ : G, M τ := fun u =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => hM τ u)
  have hSumZeroOutside : ∀ u, u ∉ Set.Icc 0 T → ∑ τ : G, F τ u = 0 := fun u hu =>
    Finset.sum_eq_zero fun τ _ => hz τ u hu
  obtain ⟨hhi, hLowerBound⟩ := AnalyticIntegrals.integrable_and_sq_of_bounded_support hSumMeasurable hAbsSumLeSumM hSumZeroOutside
  have hPl := FourierL2Bound.lintegral_norm_sq_fourier_le hSumMeasurable hhi hLowerBound
  have hS : ∀ t : ℝ, ∑ τ : G, truncFourier T (F τ) t =
      ∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I) := by
    intro t
    have hTransformEqIntegral : ∀ τ, truncFourier T (F τ) t = ∫ u : ℝ, (F τ u : ℂ) * cexp (t * u * I) := by
      intro τ
      exact AnalyticIntegrals.intervalIntegral_eq_integral_Icc hT.le fun u hu => by simp [hz τ u hu]
    have hint : ∀ τ ∈ (Finset.univ : Finset G),
        Integrable fun u : ℝ => (F τ u : ℂ) * cexp (t * u * I) := by
      intro τ _
      have hFMeasurable := (hF τ).1
      have hmeas : Measurable fun u : ℝ => (F τ u : ℂ) * cexp (t * u * I) := by fun_prop
      refine ((hFAndSqIntegrable τ).1.norm).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      have e : (t : ℂ) * u * I = ((t * u : ℝ) : ℂ) * I := by push_cast; ring
      simp only [norm_mul, e, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, le_refl]
    simp_rw [hTransformEqIntegral]
    rw [← integral_finset_sum _ hint]
    congr 1; funext u
    push_cast
    rw [Finset.sum_mul]
  have hP0 : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := Finset.sum_nonneg fun τ _ =>
    intervalIntegral.integral_nonneg hT.le fun u _ => sq_nonneg _
  have hK : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hCS : ∫ u, (∑ τ : G, F τ u) ^ 2 ≤
      Fintype.card G * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by
    have hsq : ∀ τ, ∫ u in (0 : ℝ)..T, F τ u ^ 2 = ∫ u, F τ u ^ 2 := fun τ =>
      AnalyticIntegrals.intervalIntegral_eq_integral_Icc hT.le fun u hu => by simp [hz τ u hu]
    simp_rw [hsq]
    rw [← integral_finset_sum _ fun τ _ => (hFAndSqIntegrable τ).2, ← integral_const_mul]
    refine integral_mono hLowerBound
      ((integrable_finset_sum _ fun τ _ => (hFAndSqIntegrable τ).2).const_mul _) fun u => ?_
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G)) (f := fun τ => F τ u)
    simpa [Finset.card_univ] using this
  set f : ℝ → ℝ := fun t => ((1 / 2 + δ + t * I - 1)⁻¹).re *
      ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 / Fintype.card G with hf
  by_cases hfi : Integrable f
  · have hneg : ∫ t, -f t ≤ 8 * Real.pi * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by
      have hOfRealNegFUpper : ∀ t, ENNReal.ofReal (-f t) ≤ ENNReal.ofReal (4 / Fintype.card G) *
          ENNReal.ofReal (‖∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I)‖ ^ 2) := by
        intro t
        rw [← ENNReal.ofReal_mul (by positivity), ← hS t]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨_, h4⟩ := AnalyticIntegrals.re_inv_half_add_sub_one_bounds hδ hDeltaSpec t
        simp only [hf]
        have hX : 0 ≤ ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 := by positivity
        have e1 : -(((1 / 2 + δ + t * I - 1)⁻¹).re * ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 /
            Fintype.card G) = -((1 / 2 + δ + t * I - 1)⁻¹).re * ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 /
            Fintype.card G := by ring
        have e2 : 4 / (Fintype.card G : ℝ) * ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 =
            4 * ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 / Fintype.card G := by ring
        rw [e1, e2]
        gcongr
        linarith
      have hl : ENNReal.ofReal (∫ t, -f t) ≤
          ENNReal.ofReal (8 * Real.pi * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (f := fun t => -f t) hfi.neg (Filter.Eventually.of_forall fun t => by
          obtain ⟨h0, _⟩ := AnalyticIntegrals.re_inv_half_add_sub_one_bounds hδ hDeltaSpec t
          simp only [hf, Pi.zero_apply]
          have : ((1 / 2 + δ + t * I - 1)⁻¹).re * ‖∑ τ : G, truncFourier T (F τ) t‖ ^ 2 /
              Fintype.card G ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity))
              hK.le
          linarith)]
        calc ∫⁻ t, ENNReal.ofReal (-f t)
            ≤ ∫⁻ t : ℝ, ENNReal.ofReal (4 / Fintype.card G) * ENNReal.ofReal
                (‖∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I)‖ ^ 2) :=
              lintegral_mono hOfRealNegFUpper
          _ = ENNReal.ofReal (4 / Fintype.card G) * ∫⁻ t : ℝ, ENNReal.ofReal
                (‖∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I)‖ ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (4 / Fintype.card G) *
                ENNReal.ofReal (2 * Real.pi * ∫ u, (∑ τ : G, F τ u) ^ 2) := mul_le_mul' le_rfl hPl
          _ = ENNReal.ofReal (4 / Fintype.card G * (2 * Real.pi * ∫ u, (∑ τ : G, F τ u) ^ 2)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              calc 4 / (Fintype.card G : ℝ) * (2 * Real.pi * ∫ u, (∑ τ : G, F τ u) ^ 2)
                  ≤ 4 / (Fintype.card G : ℝ) * (2 * Real.pi *
                      (Fintype.card G * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
                    gcongr
                _ = _ := by field_simp; ring
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hl
    rw [integral_neg] at hneg
    linarith
  · rw [integral_undef hfi]
    have : 0 ≤ 8 * Real.pi * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by positivity
    linarith

end ZetaTheory
