/- Reading edition
Establishes closure properties of quadratic exponential growth bounds and constructs an
entire continuation of (s − 1)L(s) with polynomial growth on Re(s) ≥ −½.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.C.CompletedHeckeFunctionGrowth
import P.Analytic.R.ReciprocalGammaGrowthBounds
import P.Analytic.P.PolynomialBoundsAcrossVerticalStrips
import P.Analytic.H.HeckeSeriesRightHalfPlaneBound

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private def HasGaussianGrowth (g : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)

private lemma growth_constant_nonneg (g : ℂ → ℂ) (C : ℝ) (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)) :
    0 ≤ C := by
  have h0 := h 0
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

private lemma quadratic_exp_growth_mul (g h : ℂ → ℂ) (hg : HasGaussianGrowth g) (hh : HasGaussianGrowth h) : HasGaussianGrowth (fun s => g s * h s) := by
  obtain ⟨C₁, h₁⟩ := hg
  obtain ⟨C₂, h₂⟩ := hh
  have c1 := growth_constant_nonneg g C₁ h₁
  have c2 := growth_constant_nonneg h C₂ h₂
  refine ⟨C₁ * C₂ + C₁ + C₂, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have hCProdNonneg : 0 ≤ C₁ * C₂ := mul_nonneg c1 c2
  calc ‖g s * h s‖ = ‖g s‖ * ‖h s‖ := norm_mul _ _
    _ ≤ (C₁ * Real.exp (C₁ * ‖s‖ ^ 2)) * (C₂ * Real.exp (C₂ * ‖s‖ ^ 2)) :=
        mul_le_mul (h₁ s) (h₂ s) (norm_nonneg _) (mul_nonneg c1 (Real.exp_pos _).le)
    _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * ‖s‖ ^ 2) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma quadratic_exp_growth_one : HasGaussianGrowth (fun _ => 1) :=
  ⟨1, fun s => by rw [norm_one, one_mul, one_mul]; exact Real.one_le_exp (by positivity)⟩

private lemma quadratic_exp_growth_pow (g : ℂ → ℂ) (hg : HasGaussianGrowth g) (n : ℕ) : HasGaussianGrowth (fun s => g s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using quadratic_exp_growth_one
  | succ n ih => simpa only [pow_succ] using quadratic_exp_growth_mul _ _ ih hg

private lemma quadratic_exp_growth_add_one (g : ℂ → ℂ) (hg : HasGaussianGrowth g) : HasGaussianGrowth (fun s => g (s + 1)) := by
  obtain ⟨C, hC⟩ := hg
  have c0 := growth_constant_nonneg g C hC
  have e0 : 0 ≤ C * Real.exp (2 * C) := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp (2 * C) + 2 * C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s + 1‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 := by
    have h2 := norm_add_le s 1
    rw [norm_one] at h2
    calc ‖s + 1‖ ^ 2 ≤ (‖s‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ 2 * ‖s‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖s‖ - 1)]
  calc ‖g (s + 1)‖ ≤ C * Real.exp (C * ‖s + 1‖ ^ 2) := hC _
    _ ≤ C * Real.exp (C * (2 * ‖s‖ ^ 2 + 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp (2 * C)) * Real.exp ((2 * C) * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp (2 * C) + 2 * C) * Real.exp ((C * Real.exp (2 * C) + 2 * C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma quadratic_growth_of_three_halves (g : ℂ → ℂ) (C : ℝ)
    (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) : HasGaussianGrowth g := by
  have c0 : 0 ≤ C := by
    have h0 := h 0
    rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have e0 : 0 ≤ C * Real.exp C := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp C + C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + ‖s‖ ^ 2 := by
    rcases le_total ‖s‖ 1 with hs | hs
    · have := Real.rpow_le_one (norm_nonneg s) hs (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (3 / 2 : ℝ) ≤ 2)
      rw [Real.rpow_two] at this
      linarith
  calc ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := h s
    _ ≤ C * Real.exp (C * (1 + ‖s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp C) * Real.exp (C * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp C + C) * Real.exp ((C * Real.exp C + C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

theorem exists_entire_regularized_lseries (c : HeckeCharacter K) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lSeries s) ∧
    ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B := by
  obtain ⟨ξ, hXiDiff, hξ, -, hXiProp, ⟨C₁, hgr⟩, ⟨C₂, N, hPolyBound⟩⟩ := exists_completed_hecke_function c
  set r := nrRealPlaces K - c.realSignPlaces.card with hr
  set a := c.realSignPlaces.card with ha
  set q := nrComplexPlaces K with hq
  have hinv : ∀ s : ℂ, (c.heckeGammaFactor s)⁻¹ =
      (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q := by
    intro s
    rw [HeckeCharacter.heckeGammaFactor, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]
  have hGammaRInvDiff : Differentiable ℂ fun s : ℂ => (Gammaℝ s)⁻¹ := differentiable_Gammaℝ_inv
  have hInvGammaShiftDiff : Differentiable ℂ fun s : ℂ => (Gammaℝ (s + 1))⁻¹ :=
    hGammaRInvDiff.comp (differentiable_id.add_const 1)
  have hGammaCInvEq : ∀ s : ℂ, (Gammaℂ s)⁻¹ = (Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹ := by
    intro s
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  have hGammaCInvDiff : Differentiable ℂ fun s : ℂ => (Gammaℂ s)⁻¹ := by
    simp only [hGammaCInvEq]
    exact hGammaRInvDiff.mul hInvGammaShiftDiff
  have hInvFactorDiff : Differentiable ℂ fun s : ℂ => (c.heckeGammaFactor s)⁻¹ := by
    simp only [hinv]
    exact ((hGammaRInvDiff.pow r).mul (hInvGammaShiftDiff.pow a)).mul (hGammaCInvDiff.pow q)
  have hgne : ∀ s : ℂ, 0 < s.re → c.heckeGammaFactor s ≠ 0 := by
    intro s hs
    have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
    have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have h3 : Gammaℂ s ≠ 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one]; exact mul_ne_zero h1 h2
    rw [HeckeCharacter.heckeGammaFactor]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
  set G : ℂ → ℂ := fun s => ξ s * (c.heckeGammaFactor s)⁻¹ with hG
  have hGDiff : Differentiable ℂ G := hXiDiff.mul hInvFactorDiff
  have hGZero : G 0 = 0 := by
    have hGammaRZero : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
    have hGammaCZero : Gammaℂ 0 = 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one, hGammaRZero, zero_mul]
    by_cases hrq : r = 0 ∧ q = 0
    · have hrank := card_add_two_mul_card_eq_rank (K := K)
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hle : nrRealPlaces K ≤ a := Nat.sub_eq_zero_iff_le.mp hrq.1
      have hFinsetNonempty : c.realSignPlaces.Nonempty := by
        rw [← Finset.card_pos]
        rw [← hq, hrq.2] at hrank
        omega
      simp only [hG, hXiProp hFinsetNonempty, zero_mul]
    · have hz : c.heckeGammaFactor 0 = 0 := by
        rw [HeckeCharacter.heckeGammaFactor, hGammaRZero, hGammaCZero]
        rcases not_and_or.mp hrq with h | h
        · rw [← hr, zero_pow h, zero_mul, zero_mul]
        · rw [← hq, zero_pow h, mul_zero]
      simp only [hG, hz, inv_zero, mul_zero]
  obtain ⟨f, hfd, hf⟩ := exists_entire_div_of_zero hGDiff hGZero
  have hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lSeries s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      linarith
    have hgs := hgne s (by linarith)
    have h1 := hf s
    simp only [hG, hξ s hs] at h1
    apply mul_left_cancel₀ hs0
    rw [h1]
    field_simp
  have hGGrowth : HasGaussianGrowth G := by
    have hXiGrowth : HasGaussianGrowth ξ := quadratic_growth_of_three_halves ξ C₁ hgr
    have hR : HasGaussianGrowth fun s : ℂ => (Gammaℝ s)⁻¹ := inv_gammaReal_growth_bound
    have hGammaCGrowth : HasGaussianGrowth fun s : ℂ => (Gammaℂ s)⁻¹ := inv_gammaComplex_growth_bound
    have hP : HasGaussianGrowth fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q :=
      quadratic_exp_growth_mul (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a) (fun s : ℂ => (Gammaℂ s)⁻¹ ^ q)
        (quadratic_exp_growth_mul (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r) (fun s : ℂ => (Gammaℝ (s + 1))⁻¹ ^ a)
          (quadratic_exp_growth_pow _ hR r) (quadratic_exp_growth_pow (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) (quadratic_exp_growth_add_one _ hR) a))
        (quadratic_exp_growth_pow _ hGammaCGrowth q)
    have hP' : HasGaussianGrowth fun s : ℂ => (c.heckeGammaFactor s)⁻¹ := by simpa only [hinv] using hP
    exact quadratic_exp_growth_mul ξ _ hXiGrowth hP'
  obtain ⟨growthConst, hGrowthBound⟩ := hGGrowth
  have cG := growth_constant_nonneg G growthConst hGrowthBound
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hfd.continuous.continuousOn
  set C₀ := max growthConst M with hC₀
  have hStripGrowth : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) := by
    intro s _ _
    have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
    have c0 : 0 ≤ C₀ := le_trans cG (le_max_left _ _)
    rcases le_total ‖s‖ 1 with hs | hs
    · have h1 : ‖f s‖ ≤ M := hM s (by simpa using hs)
      calc ‖f s‖ ≤ M := h1
        _ ≤ C₀ := le_max_right _ _
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            le_mul_of_one_le_right c0 (Real.one_le_exp (mul_nonneg c0 hx))
    · have h1 : ‖s‖ * ‖f s‖ = ‖G s‖ := by rw [← norm_mul, hf s]
      calc ‖f s‖ ≤ ‖s‖ * ‖f s‖ := le_mul_of_one_le_left (norm_nonneg _) hs
        _ = ‖G s‖ := h1
        _ ≤ growthConst * Real.exp (growthConst * ‖s‖ ^ 2) := hGrowthBound s
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            mul_le_mul (le_max_left _ _)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
              (Real.exp_pos _).le c0
  obtain ⟨C₃, hConstBound⟩ := hecke_series_bounded_on_re_ge_two c
  set C₂' := max C₂ 0 with hC2LeShift
  set C₃' := max C₃ 0 with hCThreePrime
  have c2 : 0 ≤ C₂' := le_max_right _ _
  have hCPrimeNonneg : 0 ≤ C₃' := le_max_right _ _
  set C := 2 * C₂' + C₃' with hC
  have hPowLeSucc : ∀ s : ℂ, (1 + ‖s‖) ^ N ≤ (1 + ‖s‖) ^ (N + 1) := fun s =>
    pow_le_pow_right₀ (by linarith [norm_nonneg s]) (Nat.le_succ N)
  have hPowNonneg : ∀ s : ℂ, 0 ≤ (1 + ‖s‖) ^ (N + 1) := fun s => by positivity
  have ha' : ∀ s : ℂ, s.re = -1 / 2 → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have hHalfLeNorm : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs] at this
      norm_num at this
      linarith
    have h1 : ‖s‖ * ‖f s‖ = ‖ξ s‖ * ‖c.heckeGammaFactor s‖⁻¹ := by
      rw [← norm_mul, hf s, hG, norm_mul, norm_inv]
    have hxi : ‖ξ s‖ ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.heckeGammaFactor s‖ := by
      calc ‖ξ s‖ ≤ C₂ * (1 + ‖s‖) ^ N * ‖c.heckeGammaFactor s‖ := hPolyBound s hs
        _ = C₂ * ((1 + ‖s‖) ^ N * ‖c.heckeGammaFactor s‖) := by ring
        _ ≤ C₂' * ((1 + ‖s‖) ^ N * ‖c.heckeGammaFactor s‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C₂' * (1 + ‖s‖) ^ N * ‖c.heckeGammaFactor s‖ := by ring
    have hNormMulInvLeOne : ‖c.heckeGammaFactor s‖ * ‖c.heckeGammaFactor s‖⁻¹ ≤ 1 := by
      rcases eq_or_ne ‖c.heckeGammaFactor s‖ 0 with h | h
      · rw [h, zero_mul]; exact zero_le_one
      · rw [mul_inv_cancel₀ h]
    have hQ : 0 ≤ C₂' * (1 + ‖s‖) ^ N := by positivity
    have h2 : ‖s‖ * ‖f s‖ ≤ C₂' * (1 + ‖s‖) ^ N := by
      rw [h1]
      calc ‖ξ s‖ * ‖c.heckeGammaFactor s‖⁻¹
          ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.heckeGammaFactor s‖ * ‖c.heckeGammaFactor s‖⁻¹ :=
            mul_le_mul_of_nonneg_right hxi (inv_nonneg.mpr (norm_nonneg _))
        _ = C₂' * (1 + ‖s‖) ^ N * (‖c.heckeGammaFactor s‖ * ‖c.heckeGammaFactor s‖⁻¹) := by ring
        _ ≤ C₂' * (1 + ‖s‖) ^ N * 1 := mul_le_mul_of_nonneg_left hNormMulInvLeOne hQ
        _ = C₂' * (1 + ‖s‖) ^ N := mul_one _
    have h3 : ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := by nlinarith [norm_nonneg (f s)]
    calc ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := h3
      _ ≤ 2 * (C₂' * (1 + ‖s‖) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPowLeSucc s) c2) (by norm_num)
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [hPowNonneg s, mul_nonneg hCPrimeNonneg (hPowNonneg s)]
  have hb' : ∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have hL : ‖c.lSeries s‖ ≤ C₃' := (hConstBound s hs).trans (le_max_left _ _)
    have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
      have := norm_sub_le s 1
      rw [norm_one] at this
      linarith
    have hSelfLePow : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ (N + 1) :=
      le_self_pow₀ (by linarith [norm_nonneg s]) (Nat.succ_ne_zero N)
    rw [hfeq s (by linarith), norm_mul]
    calc ‖s - 1‖ * ‖c.lSeries s‖ ≤ (1 + ‖s‖) * C₃' :=
          mul_le_mul hs1 hL (norm_nonneg _) (by linarith [norm_nonneg s])
      _ ≤ (1 + ‖s‖) ^ (N + 1) * C₃' := mul_le_mul_of_nonneg_right hSelfLePow hCPrimeNonneg
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [hPowNonneg s, mul_nonneg c2 (hPowNonneg s)]
  obtain ⟨C', hC'⟩ := polynomial_bound_across_strip hfd (by norm_num : (-1 / 2 : ℝ) < 2) hStripGrowth ha' hb'
  refine ⟨f, hfd, hfeq, C', ((N + 1 : ℕ) : ℝ), fun s hs => ?_⟩
  rw [Real.rpow_natCast]
  exact hC' s hs

end HeckeAnalysis

end Deduction2
