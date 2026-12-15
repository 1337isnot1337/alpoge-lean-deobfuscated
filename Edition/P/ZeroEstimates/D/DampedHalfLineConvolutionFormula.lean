/- Reading edition
Uses linear growth of a Lipschitz function to establish exponential integrability and
express a damped convolution through its Laplace transform on a vertical line.
-/

module

public import P.ZeroEstimates.S.SmoothBumpInverseFourierKernel

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem abs_le_of_lipschitz_on_nonneg (hG : LipschitzOnWith L G (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    |G t| ≤ |G 0| + L * t := by
  have h := hG.dist_le_mul t ht 0 (Set.mem_Ici.2 le_rfl)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht] at h
  have := abs_sub_abs_le_abs_sub (G t) (G 0)
  linarith

theorem integrable_on_laplace_integrand (hG : LipschitzOnWith L G (Set.Ici 0)) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => (|G 0| + L * t) * Real.exp (-s.re * t)) (Set.Ioi 0) := by
    have h1 := exp_neg_integrableOn_Ioi 0 hs
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hs
    simp only [Real.rpow_one] at h2
    have h3 : IntegrableOn (fun t : ℝ => |G 0| * Real.exp (-s.re * t) +
        (L : ℝ) * (t * Real.exp (-s.re * t))) (Set.Ioi 0) :=
      (h1.const_mul |G 0|).add (h2.const_mul (L : ℝ))
    exact h3.congr_fun (fun t _ => by ring) measurableSet_Ioi
  refine hb.mono' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => (G t : ℂ) * Complex.exp (-s * t)) (Set.Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hG.continuousOn.mono Set.Ioi_subset_Ici_self)).mul (by fun_prop)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hNegSMulTRe : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hNegSMulTRe]
    exact mul_le_mul_of_nonneg_right (abs_le_of_lipschitz_on_nonneg hG (le_of_lt ht)) (Real.exp_pos _).le

noncomputable def dampedPositiveExtension (G : ℝ → ℝ) (σ : ℝ) (t : ℝ) : ℂ :=
  Set.indicator (Set.Ioi 0) (fun t : ℝ => (G t : ℂ) * Complex.exp (-(σ : ℂ) * t)) t

theorem integrable_damped_positive_extension (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (dampedPositiveExtension G σ) := by
  unfold dampedPositiveExtension
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact integrable_on_laplace_integrand hG (s := (σ : ℂ)) (by simpa using hσ)

theorem damped_convolution_eq_laplace_integral (hG : LipschitzOnWith L G (Set.Ici 0))
    (hLaplace : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    ∫ u : ℝ, dampedPositiveExtension G σ (T - u) * inverseBumpKernel u =
      ∫ ξ : ℝ, complexBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I) := by
  have hg := integrable_damped_positive_extension hG hσ
  simp_rw [inverseBumpKernel_eq_integral, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1
    funext ξ
    have h1 : (fun u : ℝ => dampedPositiveExtension G σ (T - u) *
        (Complex.exp (2 * π * (u * ξ) * Complex.I) * complexBump ξ)) =
        fun u => (fun t : ℝ => dampedPositiveExtension G σ t *
          (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complexBump ξ)) (T - u) := by
      funext u
      simp
    rw [h1]
    refine (integral_sub_left_eq_self (fun t : ℝ => dampedPositiveExtension G σ t *
      (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complexBump ξ)) volume T).trans ?_
    have h2 : ∀ t : ℝ, dampedPositiveExtension G σ t *
        (Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) * complexBump ξ) =
        Set.indicator (Set.Ioi 0) (fun t : ℝ =>
          (complexBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I)) *
            ((G t : ℂ) * Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t))) t := by
      intro t
      simp only [dampedPositiveExtension, Set.indicator]
      split_ifs
      · have he : Complex.exp (-(σ : ℂ) * t) * Complex.exp (2 * π * ((T - t) * ξ) * Complex.I) =
            Complex.exp (2 * π * (T * ξ) * Complex.I) *
              Complex.exp (-(σ + 2 * π * ξ * Complex.I) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        linear_combination ((G t : ℂ) * complexBump ξ) * he
      · simp
    simp_rw [h2]
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, ← hLaplace _ (by simp [hσ])]
  · have hb : Integrable (fun z : ℝ × ℝ => ‖dampedPositiveExtension G σ (T - z.1)‖ * ‖complexBump z.2‖)
        (volume.prod volume) :=
      (hg.comp_sub_left T).norm.mul_prod bumpSchwartz.integrable.norm
    refine hb.mono' ?_ ?_
    · have hc : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (2 * π * ((z.1 : ℂ) * z.2) * Complex.I) * complexBump z.2) :=
        (Complex.continuous_exp.comp ((continuous_const.mul
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp continuous_snd))).mul continuous_const)).mul
          (complexBump_continuous.comp continuous_snd)
      exact (hg.comp_sub_left T).aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, norm_mul, Complex.norm_exp]
      simp

end ZeroEstimates
