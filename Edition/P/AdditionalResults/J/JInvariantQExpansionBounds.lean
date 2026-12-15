/- Reading edition
Uses q-expansions of E4 and E6 through divisor-sum series to bound Eisenstein series, the
discriminant and j near the cusp, and assembles these into the standard analytic
interpretation of j.
-/

import Mathlib
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.J.JFunctionFoundationsAssembly
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.M.ModularBranchCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink

namespace generatedLieSubmodule

open Complex


open Complex ArithmeticFunction

theorem norm_divisor_series_le2 (k : ℕ) (hk : k ≤ 5) (q : ℂ) (hq : ‖q‖ ≤ 1 / 100000) :
    ‖∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) * q ^ ((n : ℕ) : ℤ)‖ ≤ 1001 / 1000 * ‖q‖ := by
  set r := ‖q‖ with hr
  have hrZeroCond : 0 ≤ r := norm_nonneg _
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((ArithmeticFunction.sigma k n : ℕ) : ℂ) * q ^ (n : ℤ))]
  have h0 : 0 ≤ 64 * r := by positivity
  have h1 : 64 * r < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have hb : ∀ n : ℕ, ‖((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℂ) * q ^ (((n + 1 : ℕ)) : ℤ)‖ ≤ r * (64 * r) ^ n := by
    intro n
    rw [zpow_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    have hn : ArithmeticFunction.sigma k (n + 1) ≤ 64 ^ n := by
      calc ArithmeticFunction.sigma k (n + 1) ≤ (n + 1) ^ (k + 1) := sigma_le_pow_succ k (n + 1)
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 6
        _ = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn' : ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) ≤ (64 : ℝ) ^ n := by exact_mod_cast hn
    calc ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) * r ^ (n + 1) ≤ (64 : ℝ) ^ n * r ^ (n + 1) := by gcongr
      _ = r * (64 * r) ^ n := by rw [mul_pow, pow_succ]; ring
  have key := tsum_of_norm_bounded hs hb
  refine key.trans ?_
  have h2 : 0 < 1 - 64 * r := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  nlinarith

theorem exp_neg_two_pi_le (y : ℝ) (hy : 2 ≤ y) : Real.exp (-(2 * Real.pi * y)) ≤ 1 / 100000 := by
  have hpi := Real.pi_gt_three
  have h12 : Real.exp (-(2 * Real.pi * y)) ≤ Real.exp (-12) := by
    apply Real.exp_le_exp.mpr; nlinarith
  refine h12.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have he := Real.exp_one_gt_d9
  have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have hExpOneGe : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith
  calc ((1 / 100000)⁻¹ : ℝ) ≤ (27 / 10) ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 := by gcongr

theorem norm_cexp_two_pi_I_mul (z : ℂ) : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem cube_sub_sq_norm_le (a b : ℂ) (s : ℝ) (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : s ≤ 1 / 50000) :
    ‖(1 + 240 * a) ^ 3 - (1 - 504 * b) ^ 2‖ ≤ 1740 * s := by
  have e : (1 + 240 * a) ^ 3 - (1 - 504 * b) ^ 2 =
      720 * a + 172800 * a ^ 2 + 13824000 * a ^ 3 + 1008 * b - 254016 * b ^ 2 := by ring
  rw [e]
  have s0 : 0 ≤ s := (norm_nonneg a).trans ha
  have hNormA := norm_nonneg a
  have nb := norm_nonneg b
  calc ‖720 * a + 172800 * a ^ 2 + 13824000 * a ^ 3 + 1008 * b - 254016 * b ^ 2‖
      ≤ 720 * ‖a‖ + 172800 * ‖a‖ ^ 2 + 13824000 * ‖a‖ ^ 3 + 1008 * ‖b‖ + 254016 * ‖b‖ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_ <;>
          simp [norm_pow]
    _ ≤ 720 * s + 172800 * s ^ 2 + 13824000 * s ^ 3 + 1008 * s + 254016 * s ^ 2 := by gcongr
    _ ≤ 1740 * s := by
        have : s ^ 2 ≤ s / 50000 := by nlinarith
        have : s ^ 3 ≤ s / 50000 ^ 2 := by nlinarith
        nlinarith


end generatedLieSubmodule

namespace generatedLieSubmodule


open UpperHalfPlane ModularForm

noncomputable section

def sigmaSeries2 (k : ℕ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)

theorem E4_eq_one_add_divisor_series (τ : ℍ) : E₄ τ = 1 + 240 * sigmaSeries2 3 τ := by
  have h : E₄ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₄) = 240 := E₄_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = sigmaSeries2 3 τ := rfl
  rw [h, hs]
  linear_combination (-(sigmaSeries2 3 τ)) * hc

theorem E6_eq_one_sub_divisor_series (τ : ℍ) : E₆ τ = 1 - 504 * sigmaSeries2 5 τ := by
  have h : E₆ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₆) = -504 := E₆_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (6 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = sigmaSeries2 5 τ := rfl
  rw [h, hs]
  linear_combination (sigmaSeries2 5 τ) * hc

theorem eisenstein_tail_bounds (τ : ℍ) (hy : 2 ≤ (τ : ℂ).im) :
    Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ≤ 1 / 100000 ∧
    ‖E₄ τ - 1‖ ≤ 241 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ∧
    ‖E₆ τ - 1‖ ≤ 505 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ∧
    ‖discriminant τ‖ ≤ 2 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) := by
  set r := Real.exp (-(2 * Real.pi * (τ : ℂ).im)) with hr
  have hr1 : r ≤ 1 / 100000 := exp_neg_two_pi_le _ hy
  have hrZeroCond : 0 ≤ r := (Real.exp_pos _).le
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ = r := norm_cexp_two_pi_I_mul _
  have hA : ‖sigmaSeries2 3 τ‖ ≤ 1001 / 1000 * r := by
    have := norm_divisor_series_le2 3 (by norm_num) _ (hq ▸ hr1)
    rw [hq] at this; exact this
  have hB : ‖sigmaSeries2 5 τ‖ ≤ 1001 / 1000 * r := by
    have := norm_divisor_series_le2 5 (by norm_num) _ (hq ▸ hr1)
    rw [hq] at this; exact this
  refine ⟨hr1, ?_, ?_, ?_⟩
  · rw [E4_eq_one_add_divisor_series, add_sub_cancel_left, norm_mul]; norm_num; linarith
  · rw [E6_eq_one_sub_divisor_series, sub_sub_cancel_left, norm_neg, norm_mul]; norm_num; linarith
  · rw [discriminant_eq_E₄_cube_sub_E₆_sq, E4_eq_one_add_divisor_series, E6_eq_one_sub_divisor_series, norm_div]
    have := cube_sub_sq_norm_le (sigmaSeries2 3 τ) (sigmaSeries2 5 τ) (1001 / 1000 * r) hA hB (by linarith)
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith

theorem jComplex_eq_E4_cube_div_disc (z : ℂ) (hz : 0 < z.im) :
    ModularUnlikelyIntersections.jComplex z = E₄ ⟨z, hz⟩ ^ 3 / discriminant ⟨z, hz⟩ := by
  simp only [ModularUnlikelyIntersections.jComplex, ModularUnlikelyIntersections.jScaled, ofComplex_apply_of_im_pos hz]

theorem hasDerivAt_jComplex (hChartData3 : ModularFiniteness.Z.ramanujanIdentities) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt ModularUnlikelyIntersections.jComplex (-(2 * Real.pi * Complex.I) * E₄ ⟨z, hz⟩ ^ 2 * E₆ ⟨z, hz⟩ /
      discriminant ⟨z, hz⟩) z := by
  set τ : ℍ := ⟨z, hz⟩ with hτ
  have hnhds : {w : ℂ | 0 < w.im} ∈ nhds z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have hEFourDiff : DifferentiableAt ℂ (⇑E₄ ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)).differentiableAt hnhds
  have hESixDiff : DifferentiableAt ℂ (⇑E₆ ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)).differentiableAt hnhds
  obtain ⟨-, hDerivEFour, hDerivESix⟩ := hChartData3 τ
  have c0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hDerivCompEq : deriv (⇑E₄ ∘ ofComplex) z =
      2 * Real.pi * Complex.I * ((EisensteinSeries.E2 τ * E₄ τ - E₆ τ) / 3) := by
    rw [← hDerivEFour, Derivative.normalizedDerivOfComplex]; field_simp; rfl
  have hKey24 : deriv (⇑E₆ ∘ ofComplex) z =
      2 * Real.pi * Complex.I * ((EisensteinSeries.E2 τ * E₆ τ - E₄ τ ^ 2) / 2) := by
    rw [← hDerivESix, Derivative.normalizedDerivOfComplex]; field_simp; rfl
  have h4 := hEFourDiff.hasDerivAt; rw [hDerivCompEq] at h4
  have h6 := hESixDiff.hasDerivAt; rw [hKey24] at h6
  have hCompEval : (⇑E₄ ∘ ofComplex) z = E₄ τ := by simp [Function.comp, ofComplex_apply_of_im_pos hz, hτ]
  have v6 : (⇑E₆ ∘ ofComplex) z = E₆ τ := by simp [Function.comp, ofComplex_apply_of_im_pos hz, hτ]
  have hFunEq : ModularUnlikelyIntersections.jComplex = fun w => (⇑E₄ ∘ ofComplex) w ^ 3 /
      (((⇑E₄ ∘ ofComplex) w ^ 3 - (⇑E₆ ∘ ofComplex) w ^ 2) / 1728) := by
    funext w
    simp only [ModularUnlikelyIntersections.jComplex, ModularUnlikelyIntersections.jScaled, Function.comp, discriminant_eq_E₄_cube_sub_E₆_sq]
  have hD : discriminant τ = (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 := discriminant_eq_E₄_cube_sub_E₆_sq τ
  have hDiscNe6 : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hDiscriminantNe : ((⇑E₄ ∘ ofComplex) z ^ 3 - (⇑E₆ ∘ ofComplex) z ^ 2) / 1728 ≠ 0 := by
    rw [hCompEval, v6, ← hD]; exact hDiscNe6
  have hj := (h4.pow 3).div (((h4.pow 3).sub (h6.pow 2)).div_const 1728) hDiscriminantNe
  have hj' : HasDerivAt (fun w => (⇑E₄ ∘ ofComplex) w ^ 3 /
      (((⇑E₄ ∘ ofComplex) w ^ 3 - (⇑E₆ ∘ ofComplex) w ^ 2) / 1728)) _ z := hj
  rw [hFunEq]
  refine hj'.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.sub_apply, hCompEval, v6]
  rw [hD]
  have hD' : (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 ≠ 0 := hD ▸ hDiscNe6
  rw [div_eq_div_iff (pow_ne_zero 2 hD') hD']
  ring

end


end generatedLieSubmodule

namespace generatedLieSubmodule

open UpperHalfPlane ModularForm

theorem one_sub_le_norm_of_near_one2 (a : ℂ) (s : ℝ) (h : ‖a - 1‖ ≤ s) : 1 - s ≤ ‖a‖ := by
  have := norm_sub_le a (a - 1)
  rw [sub_sub_cancel, norm_one] at this
  linarith

theorem norm_le_one_add_of_near_one2 (a : ℂ) (s : ℝ) (h : ‖a - 1‖ ≤ s) : ‖a‖ ≤ 1 + s := by
  have := norm_add_le (a - 1) 1
  rw [sub_add_cancel, norm_one] at this
  linarith

end generatedLieSubmodule

open UpperHalfPlane ModularForm in
theorem standard_interpretation_holds (hChartData3 : ModularFiniteness.Z.ramanujanIdentities) : generatedLieSubmodule := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hy
    have hz : 0 < z.im := by linarith
    obtain ⟨hr1, hSecondBound18, -, hRExp⟩ := generatedLieSubmodule.eisenstein_tail_bounds ⟨z, hz⟩ hy
    set r := Real.exp (-(2 * Real.pi * z.im)) with hr
    have hrZeroCond : 0 < r := Real.exp_pos _
    have hBoundAt2 := generatedLieSubmodule.one_sub_le_norm_of_near_one2 _ _ hSecondBound18
    have hDiscNormPos2 : 0 < ‖discriminant (⟨z, hz⟩ : ℍ)‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    have hExpMulR : Real.exp (2 * Real.pi * z.im) * r = 1 := by rw [hr, ← Real.exp_add]; simp
    rw [generatedLieSubmodule.jComplex_eq_E4_cube_div_disc z hz, norm_div, norm_pow]
    have hle : Real.exp (2 * Real.pi * z.im) / 4 ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 / ‖discriminant (⟨z, hz⟩ : ℍ)‖ := by
      rw [div_le_div_iff₀ (by norm_num) hDiscNormPos2]
      have e0 : 0 < Real.exp (2 * Real.pi * z.im) := Real.exp_pos _
      have h1 : Real.exp (2 * Real.pi * z.im) * ‖discriminant (⟨z, hz⟩ : ℍ)‖ ≤ 2 := by
        calc Real.exp (2 * Real.pi * z.im) * ‖discriminant (⟨z, hz⟩ : ℍ)‖
            ≤ Real.exp (2 * Real.pi * z.im) * (2 * r) := by gcongr
          _ = 2 := by linear_combination 2 * hExpMulR
      have h2 : (1 / 2 : ℝ) ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 := by
        have : (99 / 100 : ℝ) ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ := by linarith
        calc (1 / 2 : ℝ) ≤ (99 / 100) ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      linarith
    have hLogFourLe : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    calc 2 * Real.pi * z.im - 10 ≤ 2 * Real.pi * z.im - Real.log 4 := by linarith
      _ = Real.log (Real.exp (2 * Real.pi * z.im) / 4) := by
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      _ ≤ _ := Real.log_le_log (by positivity) hle
  · intro z hy
    have hz : 0 < z.im := by linarith
    obtain ⟨hr1, hSecondBound18, hRBound, -⟩ := generatedLieSubmodule.eisenstein_tail_bounds ⟨z, hz⟩ hy
    set r := Real.exp (-(2 * Real.pi * z.im)) with hr
    have hrZeroCond : 0 < r := Real.exp_pos _
    have hBoundAt2 := generatedLieSubmodule.norm_le_one_add_of_near_one2 _ _ hSecondBound18
    have hStdInterp := generatedLieSubmodule.one_sub_le_norm_of_near_one2 _ _ hRBound
    have hDiscNormPos2 : 0 < ‖discriminant (⟨z, hz⟩ : ℍ)‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    rw [(generatedLieSubmodule.hasDerivAt_jComplex hChartData3 z hz).deriv, generatedLieSubmodule.jComplex_eq_E4_cube_div_disc z hz]
    have hn : ‖-(2 * (Real.pi : ℂ) * Complex.I) * E₄ (⟨z, hz⟩ : ℍ) ^ 2 * E₆ (⟨z, hz⟩ : ℍ) /
        discriminant (⟨z, hz⟩ : ℍ)‖ = 2 * Real.pi * (‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * ‖E₆ (⟨z, hz⟩ : ℍ)‖) /
        ‖discriminant (⟨z, hz⟩ : ℍ)‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num; ring
    rw [hn, norm_div, norm_pow]
    apply div_le_div_of_nonneg_right _ hDiscNormPos2.le
    have hpi := Real.pi_gt_three
    have hKey24 : ‖E₄ (⟨z, hz⟩ : ℍ)‖ ≤ 2 * Real.pi * ‖E₆ (⟨z, hz⟩ : ℍ)‖ := by nlinarith
    calc ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 = ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * ‖E₄ (⟨z, hz⟩ : ℍ)‖ := by ring
      _ ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * (2 * Real.pi * ‖E₆ (⟨z, hz⟩ : ℍ)‖) := by gcongr
      _ = _ := by ring
  · intro z hz h0 h1
    have hz' : 0 < z.im := hz
    rw [(generatedLieSubmodule.hasDerivAt_jComplex hChartData3 z hz').deriv]
    rw [generatedLieSubmodule.jComplex_eq_E4_cube_div_disc z hz'] at h0 h1
    have hD := discriminant_eq_E₄_cube_sub_E₆_sq (⟨z, hz'⟩ : ℍ)
    have hDiscNe6 := discriminant_ne_zero (⟨z, hz'⟩ : ℍ)
    have h4 : E₄ (⟨z, hz'⟩ : ℍ) ≠ 0 := by
      intro h; apply h0; rw [h]; simp
    have h6 : E₆ (⟨z, hz'⟩ : ℍ) ≠ 0 := by
      intro h; apply h1
      rw [h] at hD
      rw [div_eq_iff hDiscNe6, hD]; ring
    have c0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr c0) (pow_ne_zero _ h4)) h6) hDiscNe6
  · intro x
    obtain ⟨τ, hτ⟩ := ModularUnlikelyIntersections.J.siegel_action_properties x
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
    refine ⟨((g • τ : ℍ) : ℂ), ⟨(g • τ).coe_im_pos, hg.2, ?_⟩, ?_⟩
    · have h1 := hg.1
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg ((g • τ : ℍ) : ℂ)]
    · rw [ModularUnlikelyIntersections.jComplex, ofComplex_apply]
      exact (ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.2.1 g τ).1.trans hτ
  · intro z _
    exact discriminant_ne_zero _
  · exact ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.1.2
  · intro z hz e
    have hz' : 0 < z.im := hz
    have hImPos : 0 < (z + e).im := by simpa using hz'
    have hTranslate : ofComplex (z + e) = ModularGroup.T ^ e • ofComplex z := by
      ext
      rw [ofComplex_apply_of_im_pos hImPos, modular_T_zpow_smul, coe_vadd, ofComplex_apply_of_im_pos hz']
      simp [add_comm]
    show discriminant (ofComplex (z + e)) = discriminant (ofComplex z)
    rw [hTranslate, (ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.2.1 _ _).2]
    simp [ModularGroup.coe_T_zpow]

end EffectiveZilberPink
