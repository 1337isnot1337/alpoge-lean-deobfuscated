/- Reading edition
Defines a corrected logarithmic derivative integrand and uses holomorphy and vertical
decay to equate its integrals along the lines with real parts 2 and 3/5.
-/

module

public import P.Zeta.S.SmoothedRampExplicitFormulaKernel
public import P.Zeta.R.RampMellinTransformBounds
public import P.Zeta.L.LogDerivativeZeroExpansion
public import P.Zeta.V.VerticalContourShift
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ZetaTheory.LogDerivativeContourShift

open Complex MeasureTheory
open Filter Topology

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def regularizedIntegrand (D : LogDerivDecomposition sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * rampMellinKernel ξ h s +
    dslope (fun z => rampMellinKernel ξ h z - rampMellinKernel ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)

theorem log_two_add_abs_le_four_sqrt (y : ℝ) : Real.log (2 + |y|) ≤ 4 * √(1 + |y|) := by
  have hy0 := abs_nonneg y
  have e : (2 : ℝ) + |y| = 1 + (1 + |y|) := by ring
  rw [e]
  have h1 := Real.log_sqrt (show (0 : ℝ) ≤ 1 + (1 + |y|) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (1 + |y|) by positivity))
  have h3 : √(1 + (1 + |y|)) ≤ 2 * √(1 + |y|) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  linarith

theorem smoothing_kernel_norm_le {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (h0 : 3 / 5 ≤ s.re)
    (h1 : s.re ≤ 2) :
    ‖rampMellinKernel ξ h s‖ ≤ 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
  have hy0 := abs_nonneg s.im
  have hHNeZero := hh.ne'
  have hsn : 3 / 10 * (1 + |s.im|) ≤ ‖s‖ := by
    have a1 := Complex.re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    linarith
  have hOneLeS : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at a1
    rw [Complex.add_im, Complex.one_im, add_zero] at a2
    linarith
  have hb := norm_rampMellin_le hξ hh (s := s) (by linarith)
  have hCubeNonneg : 0 ≤ (1 + ξ + h) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hP : (ξ + h) ^ (s.re + 1) ≤ (1 + ξ + h) ^ (3 : ℝ) :=
    le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hNormProdLower : 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) ≤ ‖s‖ * ‖s + 1‖ :=
    mul_le_mul hsn hOneLeS (by positivity) (norm_nonneg _)
  have hden : h * (3 / 20 * (1 + |s.im|) ^ 2) ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have e : 3 / 20 * (1 + |s.im|) ^ 2 = 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) := by ring
    rw [e]
    exact hNormProdLower
  have hHMulPos : 0 < h * (3 / 20 * (1 + |s.im|) ^ 2) := mul_pos hh (by positivity)
  calc ‖rampMellinKernel ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := hb
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (norm_nonneg _))
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * (3 / 20 * (1 + |s.im|) ^ 2)) :=
        div_le_div_of_nonneg_left (by linarith) hHMulPos hden
    _ = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
        field_simp <;> ring

theorem differentiableOn_kernel_dslope {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    DifferentiableOn ℂ (dslope (fun z => rampMellinKernel ξ h z - rampMellinKernel ξ h 1 * (2 / (z + 1))) 1)
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_dslope
    (hU.mem_nhds (by show (0 : ℝ) < (1 : ℂ).re; norm_num))).2 ?_
  intro z hz
  have hz' : 0 < z.re := hz
  have hZAddOneNe : z + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (rampMellinKernel ξ h) z := differentiableAt_rampMellin hξ hh hz'
  have h2 : DifferentiableAt ℂ (fun z : ℂ => rampMellinKernel ξ h 1 * (2 / (z + 1))) z := by
    fun_prop (disch := exact hZAddOneNe)
  exact (h1.sub h2).differentiableWithinAt

theorem kernel_dslope_norm_decay {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) : ∃ boundConst2 : ℝ, 0 ≤ boundConst2 ∧
    ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖dslope (fun z => rampMellinKernel ξ h z - rampMellinKernel ξ h 1 * (2 / (z + 1))) 1 s‖ ≤
        boundConst2 / (1 + |s.im|) ^ 2 := by
  have hd := differentiableOn_kernel_dslope hξ hh
  have hRectSubset : (Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    show 0 < z.re
    linarith [hz.1.1]
  obtain ⟨boundConst, hBound⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.mono hRectSubset)
  obtain ⟨decayConst, hKDef6⟩ : ∃ decayConst : ℝ, decayConst = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  have hKBoundNonneg : 0 ≤ decayConst := by
    rw [hKDef6]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨t1, hT1Def⟩ : ∃ t1 : ℝ, t1 = ‖rampMellinKernel ξ h 1‖ := ⟨_, rfl⟩
  have hT1Nonneg : 0 ≤ t1 := by rw [hT1Def]; exact norm_nonneg _
  have hParamNonneg3 := abs_nonneg boundConst
  refine ⟨9 * |boundConst| + 3 / 2 * (decayConst + 4 * t1), by positivity, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases hy2 : |s.im| ≤ 2
  · have hmem : s ∈ Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h0, h1⟩, abs_le.1 hy2⟩
    have hb := hBound s hmem
    have hImSqLe : (1 + |s.im|) ^ 2 ≤ 9 := by nlinarith
    have hAbsLeDiv : |boundConst| ≤ 9 * |boundConst| / (1 + |s.im|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hImSqLe hParamNonneg3]
    calc _ ≤ |boundConst| := hb.trans (le_abs_self _)
      _ ≤ 9 * |boundConst| / (1 + |s.im|) ^ 2 := hAbsLeDiv
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push_neg at hy2
    have hs1 : s ≠ 1 := by
      intro e
      rw [e, Complex.one_im, abs_zero] at hy2
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field]
    beta_reduce
    have hg1 : rampMellinKernel ξ h 1 - rampMellinKernel ξ h 1 * (2 / ((1 : ℂ) + 1)) = 0 := by norm_num
    rw [hg1, sub_zero, norm_div]
    have hn2 : ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / (1 + |s.im|) := by
      have hOneLeS : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
        have a1 := Complex.re_le_norm (s + 1)
        have a2 := Complex.abs_im_le_norm (s + 1)
        rw [Complex.add_re, Complex.one_re] at a1
        rw [Complex.add_im, Complex.one_im, add_zero] at a2
        linarith
      rw [norm_div]
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e2]
      calc 2 / ‖s + 1‖ ≤ 2 / ((1 + |s.im|) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hOneLeS
        _ = 4 / (1 + |s.im|) := by field_simp <;> ring
    have htm : ‖rampMellinKernel ξ h s‖ ≤ decayConst / (1 + |s.im|) := by
      refine (smoothing_kernel_norm_le hξ hh h0 h1).trans ?_
      rw [← hKDef6]
      exact div_le_div_of_nonneg_left hKBoundNonneg hu0 (le_self_pow₀ (by linarith) (by norm_num))
    have hgs : ‖rampMellinKernel ξ h s - rampMellinKernel ξ h 1 * (2 / (s + 1))‖ ≤ (decayConst + 4 * t1) / (1 + |s.im|) := by
      calc ‖rampMellinKernel ξ h s - rampMellinKernel ξ h 1 * (2 / (s + 1))‖
          ≤ ‖rampMellinKernel ξ h s‖ + ‖rampMellinKernel ξ h 1 * (2 / (s + 1))‖ := norm_sub_le _ _
        _ ≤ decayConst / (1 + |s.im|) + t1 * (4 / (1 + |s.im|)) := by
            rw [norm_mul, ← hT1Def]
            exact add_le_add htm (mul_le_mul_of_nonneg_left hn2 hT1Nonneg)
        _ = (decayConst + 4 * t1) / (1 + |s.im|) := by ring
    have hNormSubLower : 2 / 3 * (1 + |s.im|) ≤ ‖s - 1‖ := by
      have a2 := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at a2
      linarith
    have hQuotNonneg : 0 ≤ (decayConst + 4 * t1) / (1 + |s.im|) := div_nonneg (by linarith) hu0.le
    calc ‖rampMellinKernel ξ h s - rampMellinKernel ξ h 1 * (2 / (s + 1))‖ / ‖s - 1‖
        ≤ ((decayConst + 4 * t1) / (1 + |s.im|)) / (2 / 3 * (1 + |s.im|)) :=
          (div_le_div_of_nonneg_right hgs (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left hQuotNonneg (by positivity) hNormSubLower)
      _ = 3 / 2 * (decayConst + 4 * t1) / (1 + |s.im|) ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem differentiableAt_regularizedIntegrand (D : LogDerivDecomposition sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (regularizedIntegrand D σ ξ h) z := by
  have hReZPos : 0 < z.re := by linarith
  have hLogDeriv3 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
    intro k
    have hFnNeZero : D.fn k z ≠ 0 := D.hNonvanish k z hz
    exact (((D.hDifferentiable k).analyticAt z).deriv.differentiableAt).div ((D.hDifferentiable k) z) hFnNeZero
  have hWeightDiff : DifferentiableAt ℂ (rampMellinKernel ξ h) z := differentiableAt_rampMellin hξ hh hReZPos
  have hDiffAt := (differentiableOn_kernel_dslope hξ hh).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {z : ℂ | 0 < z.re} from hReZPos))
  show DifferentiableAt ℂ (fun s => -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * rampMellinKernel ξ h s +
    dslope (fun z => rampMellinKernel ξ h z - rampMellinKernel ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)) z
  fun_prop

theorem regularized_integrand_decay (D : LogDerivDecomposition sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖regularizedIntegrand D σ ξ h s‖ ≤ K * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨constC, -, hCoefMul⟩ := D.exists_logDeriv_bound
  obtain ⟨boundConst2, hSquareCoordsSpec, hPairwise⟩ := kernel_dslope_norm_decay hξ hh
  obtain ⟨decayConst, hKDef6⟩ : ∃ decayConst : ℝ, decayConst = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  obtain ⟨coefNormSum, hCoefNormSum⟩ : ∃ coefNormSum : ℝ, coefNormSum = ∑ k, ‖D.coef σ k‖ := ⟨_, rfl⟩
  have hCoefSumNonneg : 0 ≤ coefNormSum := by rw [hCoefNormSum]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨coefNormSum * 40 * |constC| * decayConst + boundConst2, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith)
  have hImBound := log_two_add_abs_le_four_sqrt s.im
  have hLogDeriv3 : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |constC| * √(1 + |s.im|) := by
    intro k
    have hk := hCoefMul k (1 / 10) s (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e : constC * Real.log (2 + |s.im|) / (1 / 10) = 10 * (constC * Real.log (2 + |s.im|)) := by ring
    rw [e] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self constC)) hLogNonneg,
      mul_nonneg (abs_nonneg constC) (sub_nonneg.2 hImBound)]
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ coefNormSum * (40 * |constC| * √(1 + |s.im|)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [hCoefNormSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hLogDeriv3 k) (norm_nonneg _)
  have htm : ‖rampMellinKernel ξ h s‖ ≤ decayConst / (1 + |s.im|) ^ 2 := by
    rw [hKDef6]
    exact smoothing_kernel_norm_le hξ hh h0 h1
  have hTermNormLe : ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * rampMellinKernel ξ h s‖ ≤
      coefNormSum * 40 * |constC| * decayConst * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [norm_mul, norm_neg]
    calc _ ≤ coefNormSum * (40 * |constC| * √(1 + |s.im|)) * (decayConst / (1 + |s.im|) ^ 2) :=
          mul_le_mul hsum htm (norm_nonneg _) (mul_nonneg hCoefSumNonneg (by positivity))
      _ = _ := by ring
  have hcard : ‖dslope (fun z => rampMellinKernel ξ h z - rampMellinKernel ξ h 1 * (2 / (z + 1))) 1 s /
      (Fintype.card G : ℂ)‖ ≤ ‖dslope (fun z => rampMellinKernel ξ h z - rampMellinKernel ξ h 1 * (2 / (z + 1))) 1 s‖ := by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa using h1
  have hOneLeSqrt : 1 ≤ √(1 + |s.im|) := Real.one_le_sqrt.2 (by linarith)
  have hSqrtDivSqEq : √(1 + |s.im|) / (1 + |s.im|) ^ 2 = (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have hDivSqLe : boundConst2 / (1 + |s.im|) ^ 2 ≤ boundConst2 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hSquareCoordsSpec hOneLeSqrt) (by positivity)
  calc ‖regularizedIntegrand D σ ξ h s‖
      ≤ ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * rampMellinKernel ξ h s‖ +
          ‖dslope (fun z => rampMellinKernel ξ h z - rampMellinKernel ξ h 1 * (2 / (z + 1))) 1 s /
            (Fintype.card G : ℂ)‖ := norm_add_le _ _
    _ ≤ coefNormSum * 40 * |constC| * decayConst * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) + boundConst2 / (1 + |s.im|) ^ 2 :=
        add_le_add hTermNormLe (hcard.trans (hPairwise s h0 h1))
    _ ≤ (coefNormSum * 40 * |constC| * decayConst + boundConst2) * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
        rw [add_mul]
        linarith
    _ = (coefNormSum * 40 * |constC| * decayConst + boundConst2) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by rw [hSqrtDivSqEq]

theorem regularized_vertical_integrals_eq (D : LogDerivDecomposition sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable (fun t : ℝ => regularizedIntegrand D σ ξ h (2 + t * I)) ∧
    Integrable (fun t : ℝ => regularizedIntegrand D σ ξ h (3 / 5 + t * I)) ∧
    ∫ t : ℝ, regularizedIntegrand D σ ξ h (2 + t * I) = ∫ t : ℝ, regularizedIntegrand D σ ξ h (3 / 5 + t * I) := by
  obtain ⟨K, hK⟩ := regularized_integrand_decay D σ hξ hh
  have hf : ∀ z : ℂ, 3 / 5 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ (regularizedIntegrand D σ ξ h) z :=
    fun z h0 _ => differentiableAt_regularizedIntegrand D σ hξ hh (by linarith)
  have hDecay : ∀ x y : ℝ, 3 / 5 ≤ x → x ≤ 2 →
      ‖regularizedIntegrand D σ ξ h (x + y * I)‖ ≤ K * (1 + |y|) ^ (-(3 / 2 : ℝ)) := by
    intro x y hx0 hx1
    have hReEq4 : ((x : ℂ) + y * I).re = x := by simp
    have hImEq : ((x : ℂ) + y * I).im = y := by simp
    have hb := hK ((x : ℂ) + y * I) (by rw [hReEq4]; exact hx0) (by rw [hReEq4]; exact hx1)
    rwa [hImEq] at hb
  have hcont : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Continuous fun t : ℝ => regularizedIntegrand D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hReEq4 : ((x : ℂ) + t * I).re = x := by simp
    have hz := hf ((x : ℂ) + t * I) (by rw [hReEq4]; exact hx0) (by rw [hReEq4]; exact hx1)
    exact ContinuousAt.comp (g := regularizedIntegrand D σ ξ h) hz.continuousAt (by fun_prop)
  have hint : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Integrable fun t : ℝ => regularizedIntegrand D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
    refine Integrable.mono' (hI.const_mul K) (hcont x hx0 hx1).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact hDecay x t hx0 hx1
  have hε : Tendsto (fun r : ℝ => K * (1 + r) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K
    simpa [Function.comp_def] using h1
  have key := ExplicitFormula.vertical_integral_shift (f := regularizedIntegrand D σ ξ h) (x0 := 3 / 5) (x1 := 2) (by norm_num) hf
    (hint _ le_rfl (by norm_num)) (hint 2 (by norm_num) le_rfl) hε (fun x y h0 h1 => hDecay x y h0 h1)
  have hIntTwo := hint 2 (by norm_num) le_rfl
  have hIntThreeFifths := hint (3 / 5) le_rfl (by norm_num)
  push_cast at key hIntTwo hIntThreeFifths
  exact ⟨hIntTwo, hIntThreeFifths, key.symm⟩

end ZetaTheory.LogDerivativeContourShift
