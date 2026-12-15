/- Reading edition
Factors the translated sextic into six linear factors and bounds its mass uniformly after
scaling by comparing reciprocal root distances with integrable kernels.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

def radialKernel (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖u‖ * (1 + ‖u‖) ^ 3))

theorem lintegral_radialKernel_lt_top : ∫⁻ u, radialKernel u < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hPolarBound : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • radialKernel (Complex.polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) * Set.indicator (Set.Ioo (-π) π) 1 p.2 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    have hRadiusPos : (0 : ℝ) < p.1 := h1
    rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one, radialKernel, Complex.norm_polarCoord_symm,
      abs_of_pos hRadiusPos, smul_eq_mul, ← ENNReal.ofReal_mul hRadiusPos.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_of_pos hRadiusPos, Real.rpow_neg (by positivity)]
    have : (1 + p.1) ^ (3 : ℝ) = (1 + p.1) ^ (3 : ℕ) := by norm_cast
    rw [this]
    apply le_of_eq
    field_simp
  have hG : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)
  have hH : ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • radialKernel (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_mono' hT hPolarBound
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) *
          ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul
          (show AEMeasurable (fun x : ℝ => ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) volume by
            fun_prop)
          ((measurable_one.indicator measurableSet_Ioo).aemeasurable)
    _ < ⊤ := ENNReal.mul_lt_top hG hH

theorem two_root_distance_bound {W x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : W ≠ x) (hy : W ≠ y)
    (hxy : ‖x‖ ≤ K * ‖x - y‖) :
    ‖W‖ / (‖W - x‖ * ‖W - y‖) ≤ (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) := by
  have hA : 0 < ‖W - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hB : 0 < ‖W - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : ‖W‖ ≤ ‖W - x‖ + ‖x‖ := by
    have := norm_sub_norm_le W x; linarith
  have h2 : ‖x - y‖ ≤ ‖W - x‖ + ‖W - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x W y
    rw [norm_sub_rev x W] at this; exact this
  have e : (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) =
      (K + 1) * (‖W - x‖ + ‖W - y‖) / (‖W - x‖ * ‖W - y‖) := by
    field_simp; ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem three_root_distance_bound {W a b c : ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : W ≠ a) (hb : W ≠ b)
    (hc : W ≠ c) (hab : ‖a‖ ≤ K * ‖a - b‖) (hac : ‖a‖ ≤ K * ‖a - c‖) (hbc : ‖b‖ ≤ K * ‖b - c‖) :
    ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) ≤
      (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by
  have hA : 0 < ‖W - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hB : 0 < ‖W - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hC : 0 < ‖W - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hC' := hC.ne'
  have e : ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) =
      ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖) := by
    field_simp
  have h1 := two_root_distance_bound hK ha hb hab
  have h2 := two_root_distance_bound hK ha hc hac
  have h3 := two_root_distance_bound hK hb hc hbc
  rw [e]
  calc ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖)
      ≤ (K + 1) * (1 / ‖W - a‖ + 1 / ‖W - b‖) * (‖W‖ / ‖W - c‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (K + 1) * (‖W‖ / (‖W - a‖ * ‖W - c‖) + ‖W‖ / (‖W - b‖ * ‖W - c‖)) := by
        field_simp
    _ ≤ (K + 1) * ((K + 1) * (1 / ‖W - a‖ + 1 / ‖W - c‖) +
          (K + 1) * (1 / ‖W - b‖ + 1 / ‖W - c‖)) := by
        gcongr
    _ = (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by ring

def realRadialKernel (u : ℂ) : ℝ := 1 / (‖u‖ * (1 + ‖u‖) ^ 3)

theorem realRadialKernel_nonneg (u : ℂ) : 0 ≤ realRadialKernel u := by
  unfold realRadialKernel; positivity

theorem four_root_product_le_kernel_sum {W : ℂ} (r : Fin 4 → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖r i - r j‖) (hW : ∀ i, W ≠ r i) :
    ∏ i, 1 / ‖W - r i‖ ≤ (4 / δ) ^ 3 * ∑ i, realRadialKernel (W - r i) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖W - r i‖) Finset.univ_nonempty
  have hm0 : 0 < ‖W - r j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW j))
  have hDistBound : ∀ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ ≤ 4 / (δ * (1 + ‖W - r j‖)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have h1 := hsep i j hij
    have h2 : ‖r i - r j‖ ≤ ‖W - r i‖ + ‖W - r j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (r i) W (r j)
      rwa [norm_sub_rev (r i) W] at this
    have h3 := hj i (Finset.mem_univ _)
    have hpos : 0 < ‖W - r i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW i))
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hδ2) hm0.le]
  calc ∏ i, 1 / ‖W - r i‖ = 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ ≤ 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, (4 / (δ * (1 + ‖W - r j‖))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity) hDistBound)
          (by positivity)
    _ = (4 / δ) ^ 3 * realRadialKernel (W - r j) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin, realRadialKernel]
        have h1 : 0 < 1 + ‖W - r j‖ := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [show (4 : ℕ) - 1 = 3 from rfl, mul_pow]
        ring
    _ ≤ (4 / δ) ^ 3 * ∑ i, realRadialKernel (W - r i) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => realRadialKernel (W - r i))
          (fun i _ => realRadialKernel_nonneg _) (Finset.mem_univ j)

def fixedUpperRoot : ℂ := ⟨1 / 2, √2 / 2⟩

def fixedLowerRoot : ℂ := ⟨1 / 2, -(√2 / 2)⟩

def movingImaginaryPart (u : ℝ) : ℝ := √(3 * u - 4 * u ^ 2)

def realRootRadical (u : ℝ) : ℝ := √((1 - 2 * u) ^ 2 - u)

def movingUpperRoot (u : ℝ) : ℂ := ⟨2 * u, movingImaginaryPart u⟩

def movingLowerRoot (u : ℝ) : ℂ := ⟨2 * u, -movingImaginaryPart u⟩

def nearRealRoot (u : ℝ) : ℝ := -(1 - 2 * u) + realRootRadical u

def farRealRoot (u : ℝ) : ℝ := -(1 - 2 * u) - realRootRadical u

theorem fixed_quadratic_factorization (W : ℂ) : (W - fixedUpperRoot) * (W - fixedLowerRoot) = W ^ 2 - W + 3 / 4 := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [fixedUpperRoot, fixedLowerRoot, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((√2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq + (1 / 4) * hs

theorem moving_quadratic_factorization {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (W : ℂ) :
    (W - movingUpperRoot u) * (W - movingLowerRoot u) = W ^ 2 - 4 * u * W + 3 * u := by
  have hb : ((movingImaginaryPart u : ℝ) : ℂ) ^ 2 = 3 * u - 4 * u ^ 2 := by
    rw [← Complex.ofReal_pow, movingImaginaryPart, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [movingUpperRoot, movingLowerRoot, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((movingImaginaryPart u : ℝ) : ℂ) ^ 2)) * Complex.I_sq + hb

theorem real_quadratic_factorization {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 8) (W : ℂ) :
    (W - nearRealRoot u) * (W - farRealRoot u) = W ^ 2 + (2 - 4 * u) * W + u := by
  have hn : ((realRootRadical u : ℝ) : ℂ) ^ 2 = (1 - 2 * u) ^ 2 - u := by
    rw [← Complex.ofReal_pow, realRootRadical, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [nearRealRoot, farRealRoot]
  push_cast
  linear_combination -hn

theorem translated_sextic_factorization {t : ℕ} (ht : 200 ≤ t) (W : ℂ) :
    (sexticFamily (t : ℂ)).eval (1 - W) = ((t : ℂ) + 1) ^ 2 * 4 *
      ((W - fixedUpperRoot) * (W - fixedLowerRoot)) *
      ((W - movingUpperRoot (1 / ((t : ℝ) + 1))) * (W - movingLowerRoot (1 / ((t : ℝ) + 1)))) *
      ((W - nearRealRoot (1 / ((t : ℝ) + 1))) * (W - farRealRoot (1 / ((t : ℝ) + 1)))) := by
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hu1 : 1 / ((t : ℝ) + 1) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [fixed_quadratic_factorization, moving_quadratic_factorization hu0 (by linarith), real_quadratic_factorization hu0 hu1]
  have hTSuccNe : (t : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero t
  simp only [sexticFamily, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat,
    eval_one]
  push_cast
  field_simp
  ring

def fourRootKernelSum (u : ℝ) (x W : ℂ) : ℝ :=
  ∑ j, realRadialKernel (W - ![x, fixedUpperRoot, fixedLowerRoot, (farRealRoot u : ℂ)] j)

theorem four_roots_separated (x : ℂ) (d : ℝ) (hx1 : -1 / 4 ≤ x.re) (hx2 : x.re ≤ 1 / 4)
    (hd : d ≤ -1 / 2) (i j : Fin 4) (hij : i ≠ j) :
    1 / 4 ≤ ‖![x, fixedUpperRoot, fixedLowerRoot, (d : ℂ)] i -
      ![x, fixedUpperRoot, fixedLowerRoot, (d : ℂ)] j‖ := by
  have hReSep : ∀ p q : ℂ, (1 / 4 ≤ p.re - q.re ∨ 1 / 4 ≤ q.re - p.re) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_re_le_norm (p - q))
    rw [Complex.sub_re]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.re - q.re); linarith
  have hImSep : ∀ p q : ℂ, (1 / 4 ≤ p.im - q.im ∨ 1 / 4 ≤ q.im - p.im) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_im_le_norm (p - q))
    rw [Complex.sub_im]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.im - q.im); linarith
  have hs : (1 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply hReSep; simp [fixedUpperRoot, fixedLowerRoot]; first | (left; linarith) | (right; linarith))
    | (apply hImSep; simp [fixedUpperRoot, fixedLowerRoot]; first | (left; linarith) | (right; linarith))

theorem moving_root_distance_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) :
    ‖movingUpperRoot u‖ ≤ 2 * ‖movingUpperRoot u - movingLowerRoot u‖ ∧
    ‖movingUpperRoot u‖ ≤ 2 * ‖movingUpperRoot u - (nearRealRoot u : ℂ)‖ ∧
    ‖movingLowerRoot u‖ ≤ 2 * ‖movingLowerRoot u - (nearRealRoot u : ℂ)‖ ∧
    -1 / 4 ≤ nearRealRoot u ∧ nearRealRoot u ≤ 0 ∧ farRealRoot u ≤ -1 / 2 ∧
    0 ≤ 2 * u ∧ 2 * u ≤ 1 / 4 := by
  have hBNonneg : 0 ≤ movingImaginaryPart u := Real.sqrt_nonneg _
  have hb2 : movingImaginaryPart u ^ 2 = 3 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2u : 2 * u ≤ movingImaginaryPart u := (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  have hNNonneg : 0 ≤ realRootRadical u := Real.sqrt_nonneg _
  have hn2 : realRootRadical u ^ 2 = (1 - 2 * u) ^ 2 - u := Real.sq_sqrt (by nlinarith)
  have hna : realRootRadical u ≤ 1 - 2 * u := by nlinarith
  have hnb : 3 / 4 - 2 * u ≤ realRootRadical u := by nlinarith
  have hA : ‖movingUpperRoot u‖ ≤ 2 * movingImaginaryPart u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [movingUpperRoot]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hBNonneg]; linarith
  have hB : ‖movingLowerRoot u‖ ≤ 2 * movingImaginaryPart u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [movingLowerRoot]
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg hBNonneg]; linarith
  have hAB : 2 * movingImaginaryPart u ≤ ‖movingUpperRoot u - movingLowerRoot u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, movingUpperRoot, movingLowerRoot]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  have hAC : movingImaginaryPart u ≤ ‖movingUpperRoot u - (nearRealRoot u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, movingUpperRoot, Complex.ofReal_im, sub_zero]
    exact le_abs_self _
  have hBC : movingImaginaryPart u ≤ ‖movingLowerRoot u - (nearRealRoot u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, movingLowerRoot, Complex.ofReal_im, sub_zero, abs_neg]
    exact le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, by linarith⟩
  · simp only [nearRealRoot]; linarith
  · simp only [nearRealRoot]; linarith
  · simp only [farRealRoot]; linarith

theorem fourRootKernelSum_nonneg (u : ℝ) (x W : ℂ) : 0 ≤ fourRootKernelSum u x W :=
  Finset.sum_nonneg fun _ _ => realRadialKernel_nonneg _

theorem sextic_ratio_le_kernel_sums {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) {W : ℂ}
    (h1 : W ≠ fixedUpperRoot) (h2 : W ≠ fixedLowerRoot) (ha : W ≠ movingUpperRoot u)
    (hb : W ≠ movingLowerRoot u) (hc : W ≠ (nearRealRoot u : ℂ)) (hd : W ≠ (farRealRoot u : ℂ)) :
    ‖W‖ ^ 2 / (4 * ((‖W - fixedUpperRoot‖ * ‖W - fixedLowerRoot‖) *
      (‖W - movingUpperRoot u‖ * ‖W - movingLowerRoot u‖) *
      (‖W - (nearRealRoot u : ℂ)‖ * ‖W - (farRealRoot u : ℂ)‖))) ≤
    18432 * (fourRootKernelSum u (movingUpperRoot u) W + fourRootKernelSum u (movingLowerRoot u) W +
      fourRootKernelSum u (nearRealRoot u) W) := by
  obtain ⟨hab, hac, hbc, hc1, hDistUpper, hDistLower, hr1, hRootBound⟩ := moving_root_distance_bounds hu0 hu1
  have hDistinct := three_root_distance_bound (K := 2) (by norm_num) ha hb hc hab hac hbc
  have four : ∀ x : ℂ, -1 / 4 ≤ x.re → x.re ≤ 1 / 4 → W ≠ x →
      ∏ i, 1 / ‖W - ![x, fixedUpperRoot, fixedLowerRoot, (farRealRoot u : ℂ)] i‖ ≤
        (4 / (1 / 4)) ^ 3 * fourRootKernelSum u x W := by
    intro x hx1 hx2 hx
    refine four_root_product_le_kernel_sum _ (by norm_num) (by norm_num)
      (four_roots_separated x _ hx1 hx2 hDistLower) ?_
    intro i; fin_cases i <;> simpa
  have hUpperFour := four (movingUpperRoot u) (by simp [movingUpperRoot]; linarith)
    (by simp [movingUpperRoot]; linarith) ha
  have hLowerFour := four (movingLowerRoot u) (by simp [movingLowerRoot]; linarith)
    (by simp [movingLowerRoot]; linarith) hb
  have hRootFour := four (nearRealRoot u) (by simp; linarith) (by simp; linarith) hc
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hUpperFour hLowerFour hRootFour
  have hUpperSumNonneg : 0 ≤ fourRootKernelSum u (movingUpperRoot u) W :=
    Finset.sum_nonneg fun j _ => realRadialKernel_nonneg _
  have hLowerSumNonneg : 0 ≤ fourRootKernelSum u (movingLowerRoot u) W :=
    Finset.sum_nonneg fun j _ => realRadialKernel_nonneg _
  have Sc : 0 ≤ fourRootKernelSum u (nearRealRoot u) W :=
    Finset.sum_nonneg fun j _ => realRadialKernel_nonneg _
  have n1 : 0 < ‖W - fixedUpperRoot‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hNormLowerPos : 0 < ‖W - fixedLowerRoot‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  have hNormUpperPos : 0 < ‖W - movingUpperRoot u‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have nb : 0 < ‖W - movingLowerRoot u‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hNormNearPos : 0 < ‖W - (nearRealRoot u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have nd : 0 < ‖W - (farRealRoot u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  calc ‖W‖ ^ 2 / (4 * ((‖W - fixedUpperRoot‖ * ‖W - fixedLowerRoot‖) *
        (‖W - movingUpperRoot u‖ * ‖W - movingLowerRoot u‖) *
        (‖W - (nearRealRoot u : ℂ)‖ * ‖W - (farRealRoot u : ℂ)‖)))
      = ‖W‖ ^ 2 / (‖W - movingUpperRoot u‖ * ‖W - movingLowerRoot u‖ * ‖W - (nearRealRoot u : ℂ)‖) *
        (1 / (4 * (‖W - fixedUpperRoot‖ * ‖W - fixedLowerRoot‖ * ‖W - (farRealRoot u : ℂ)‖))) := by
        field_simp
    _ ≤ ((2 + 1) ^ 2 * (1 / ‖W - movingUpperRoot u‖ + 1 / ‖W - movingLowerRoot u‖ +
          2 / ‖W - (nearRealRoot u : ℂ)‖)) *
        (1 / (4 * (‖W - fixedUpperRoot‖ * ‖W - fixedLowerRoot‖ * ‖W - (farRealRoot u : ℂ)‖))) :=
        mul_le_mul_of_nonneg_right hDistinct (by positivity)
    _ = (9 / 4) * (1 / ‖W - movingUpperRoot u‖ * (1 / ‖W - fixedUpperRoot‖) *
          (1 / ‖W - fixedLowerRoot‖) * (1 / ‖W - (farRealRoot u : ℂ)‖) +
        1 / ‖W - movingLowerRoot u‖ * (1 / ‖W - fixedUpperRoot‖) *
          (1 / ‖W - fixedLowerRoot‖) * (1 / ‖W - (farRealRoot u : ℂ)‖) +
        2 * (1 / ‖W - (nearRealRoot u : ℂ)‖ * (1 / ‖W - fixedUpperRoot‖) *
          (1 / ‖W - fixedLowerRoot‖) * (1 / ‖W - (farRealRoot u : ℂ)‖))) := by
        field_simp
        ring
    _ ≤ 18432 * (fourRootKernelSum u (movingUpperRoot u) W + fourRootKernelSum u (movingLowerRoot u) W +
        fourRootKernelSum u (nearRealRoot u) W) := by
        norm_num at hUpperFour hLowerFour hRootFour ⊢
        nlinarith

theorem measurable_radialKernel : Measurable radialKernel := by
  unfold radialKernel; fun_prop

theorem radialKernel_reflected_sub (z q : ℂ) :
    radialKernel (z - (1 - q)) = ENNReal.ofReal (realRadialKernel ((1 - z) - q)) := by
  unfold radialKernel realRadialKernel
  rw [show z - (1 - q) = -((1 - z) - q) by ring, norm_neg]

theorem lintegral_four_translated_kernels (P : Fin 4 → ℂ) :
    ∫⁻ z, ∑ j, radialKernel (z - (1 - P j)) = 4 * ∫⁻ u, radialKernel u := by
  rw [lintegral_finsetSum (f := fun j z => radialKernel (z - (1 - P j))) _
    (fun j _ => measurable_radialKernel.comp (measurable_sub_const _))]
  simp only [lintegral_sub_right_eq_self radialKernel]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem translated_sum_eq_fourRootKernelSum (u : ℝ) (x z : ℂ) :
    ∑ j, radialKernel (z - (1 - ![x, fixedUpperRoot, fixedLowerRoot, (farRealRoot u : ℂ)] j)) =
      ENNReal.ofReal (fourRootKernelSum u x (1 - z)) := by
  rw [fourRootKernelSum, ENNReal.ofReal_sum_of_nonneg (fun j _ => realRadialKernel_nonneg _)]
  simp only [radialKernel_reflected_sub]

theorem eventual_sextic_mass_bound : EventualSexticMassBound := by
  obtain ⟨κ, hKappaNonneg, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∫⁻ u, radialKernel u = ENNReal.ofReal κ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal lintegral_radialKernel_lt_top.ne).symm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (884736 * κ)
  refine ⟨n + 1, 200, by omega, fun t ht => ?_⟩
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 200 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfin : ({1 - fixedUpperRoot, 1 - fixedLowerRoot, 1 - movingUpperRoot u, 1 - movingLowerRoot u,
      1 - (nearRealRoot u : ℂ), 1 - (farRealRoot u : ℂ)} : Set ℂ).Finite := Set.toFinite _
  have hae := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (volume : Measure ℂ))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 / ‖(sexticFamily (t : ℂ)).eval z‖ₑ ≤
      ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, radialKernel (z - (1 - ![movingUpperRoot u, fixedUpperRoot, fixedLowerRoot,
            (farRealRoot u : ℂ)] j)) +
         ∑ j, radialKernel (z - (1 - ![movingLowerRoot u, fixedUpperRoot, fixedLowerRoot,
            (farRealRoot u : ℂ)] j)) +
         ∑ j, radialKernel (z - (1 - ![(nearRealRoot u : ℂ), fixedUpperRoot, fixedLowerRoot,
            (farRealRoot u : ℂ)] j))) := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨hzNeA, hzNeB, hzNeUpper, hzNeLower, zc, hzDouble⟩ := hz
    have hOneSubNeA : 1 - z ≠ fixedUpperRoot := fun h => hzNeA (by rw [← h]; ring)
    have hOneSubNeB : 1 - z ≠ fixedLowerRoot := fun h => hzNeB (by rw [← h]; ring)
    have hOneSubNeUpper : 1 - z ≠ movingUpperRoot u := fun h => hzNeUpper (by rw [← h]; ring)
    have hOneSubNeLower : 1 - z ≠ movingLowerRoot u := fun h => hzNeLower (by rw [← h]; ring)
    have hOneSubNeRoot : 1 - z ≠ (nearRealRoot u : ℂ) := fun h => zc (by rw [← h]; ring)
    have wd : 1 - z ≠ (farRealRoot u : ℂ) := fun h => hzDouble (by rw [← h]; ring)
    have R := sextic_ratio_le_kernel_sums hu0 hu1 hOneSubNeA hOneSubNeB hOneSubNeUpper hOneSubNeLower hOneSubNeRoot wd
    have e := translated_sextic_factorization ht (1 - z)
    rw [sub_sub_cancel, ← hu] at e
    rw [translated_sum_eq_fourRootKernelSum, translated_sum_eq_fourRootKernelSum, translated_sum_eq_fourRootKernelSum,
      ← ENNReal.ofReal_add (fourRootKernelSum_nonneg _ _ _) (fourRootKernelSum_nonneg _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (fourRootKernelSum_nonneg _ _ _) (fourRootKernelSum_nonneg _ _ _))
        (fourRootKernelSum_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity), e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    have n1 : 0 < ‖1 - z - fixedUpperRoot‖ := norm_pos_iff.2 (sub_ne_zero.2 hOneSubNeA)
    have hNormLowerPos : 0 < ‖1 - z - fixedLowerRoot‖ := norm_pos_iff.2 (sub_ne_zero.2 hOneSubNeB)
    have hNormUpperPos : 0 < ‖1 - z - movingUpperRoot u‖ := norm_pos_iff.2 (sub_ne_zero.2 hOneSubNeUpper)
    have nb : 0 < ‖1 - z - movingLowerRoot u‖ := norm_pos_iff.2 (sub_ne_zero.2 hOneSubNeLower)
    have hNormNearPos : 0 < ‖1 - z - (nearRealRoot u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hOneSubNeRoot)
    have nd : 0 < ‖1 - z - (farRealRoot u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 wd)
    have hNormTSucc : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    have hpz : ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ =
        (t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖ := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, norm_mul, norm_div,
        Complex.norm_natCast]
      rw [norm_sub_rev z 1]; push_cast; ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos (by
      simp only [norm_mul, norm_pow, hNormTSucc, h4]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) (mul_pos n1 hNormLowerPos))
        (mul_pos hNormUpperPos nb)) (mul_pos hNormNearPos nd))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpz]
    simp only [norm_mul, norm_pow, hNormTSucc, h4]
    have hT : ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    calc ((t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖) ^ 2 / (((t : ℝ) + 1) ^ 2 * 4 *
          (‖1 - z - fixedUpperRoot‖ * ‖1 - z - fixedLowerRoot‖) *
          (‖1 - z - movingUpperRoot u‖ * ‖1 - z - movingLowerRoot u‖) *
          (‖1 - z - (nearRealRoot u : ℂ)‖ * ‖1 - z - (farRealRoot u : ℂ)‖))
        = ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) *
          (‖1 - z‖ ^ 2 / (4 * ((‖1 - z - fixedUpperRoot‖ * ‖1 - z - fixedLowerRoot‖) *
          (‖1 - z - movingUpperRoot u‖ * ‖1 - z - movingLowerRoot u‖) *
          (‖1 - z - (nearRealRoot u : ℂ)‖ * ‖1 - z - (farRealRoot u : ℂ)‖)))) := by
          field_simp
      _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) *
          (18432 * (fourRootKernelSum u (movingUpperRoot u) (1 - z) +
            fourRootKernelSum u (movingLowerRoot u) (1 - z) +
            fourRootKernelSum u (nearRealRoot u) (1 - z))) := by
          gcongr
      _ = 18432 / ((n : ℝ) + 1) ^ 2 * (fourRootKernelSum u (movingUpperRoot u) (1 - z) +
            fourRootKernelSum u (movingLowerRoot u) (1 - z) +
            fourRootKernelSum u (nearRealRoot u) (1 - z)) := by ring
  have hmeas : ∀ x : ℂ, Measurable fun z : ℂ =>
      ∑ j, radialKernel (z - (1 - ![x, fixedUpperRoot, fixedLowerRoot, (farRealRoot u : ℂ)] j)) :=
    fun x => Finset.measurable_sum _ fun j _ => measurable_radialKernel.comp (measurable_id.sub_const _)
  unfold mass2
  calc 4 * ∫⁻ z, ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 /
        ‖(sexticFamily (t : ℂ)).eval z‖ₑ
      ≤ 4 * ∫⁻ z, ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, radialKernel (z - (1 - ![movingUpperRoot u, fixedUpperRoot, fixedLowerRoot,
            (farRealRoot u : ℂ)] j)) +
         ∑ j, radialKernel (z - (1 - ![movingLowerRoot u, fixedUpperRoot, fixedLowerRoot,
            (farRealRoot u : ℂ)] j)) +
         ∑ j, radialKernel (z - (1 - ![(nearRealRoot u : ℂ), fixedUpperRoot, fixedLowerRoot,
            (farRealRoot u : ℂ)] j))) := by
        gcongr 4 * ?_
        exact lintegral_mono_ae key
    _ = ENNReal.ofReal (4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 *
          κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), lintegral_four_translated_kernels, lintegral_four_translated_kernels, lintegral_four_translated_kernels, hκ,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 * κ =
          884736 * κ / ((n : ℝ) + 1) ^ 2 by ring,
          div_le_one (by positivity)]
        nlinarith
    _ = 1 := ENNReal.ofReal_one

end ArithmeticCore.MilnorWood2.Algebra3
