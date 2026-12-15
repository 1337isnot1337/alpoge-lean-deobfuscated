/- Reading edition
Establishes continuity and linear growth bounds for a damped half-line function, passes to
the boundary of the right half-plane in a Fourier-Laplace convolution identity, and shows
the oscillatory boundary integral vanishes at infinity.
-/

module

public import P.ZeroEstimates.D.DampedHalfLineConvolutionFormula

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

theorem continuous_dampedIndicator (G : ℝ → ℝ) (t : ℝ) :
    Continuous (fun σ : ℝ => dampedPositiveExtension G σ t) := by
  unfold dampedPositiveExtension
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem ht]
    fun_prop
  · simp only [Set.indicator_of_notMem ht]
    exact continuous_const

theorem norm_dampedIndicator_le (hG : LipschitzOnWith L G (Set.Ici 0)) {σ : ℝ} (hσ : 0 ≤ σ)
    (t : ℝ) : ‖dampedPositiveExtension G σ t‖ ≤ |G 0| + L * |t| := by
  have h0 : 0 ≤ |G 0| + L * |t| := by positivity
  unfold dampedPositiveExtension
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hNegMulRe : (-(σ : ℂ) * (t : ℂ)).re = -σ * t := by simp
    rw [hNegMulRe]
    have ht' : 0 < t := ht
    have h1 : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := abs_le_of_lipschitz_on_nonneg hG ht'.le
    rw [abs_of_pos ht']
    calc |G t| * Real.exp (-σ * t) ≤ |G t| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |G 0| + L * t := by linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact h0

theorem tendsto_conv_dampedIndicator_zero (hG : LipschitzOnWith L G (Set.Ici 0))
    (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ u : ℝ, dampedPositiveExtension G σ (T - u) * inverseBumpKernel u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ, dampedPositiveExtension G 0 (T - u) * inverseBumpKernel u)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => (|G 0| + L * |T|) * ‖inverseBumpKernel u‖ + L * (|u| * ‖inverseBumpKernel u‖)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((integrable_damped_positive_extension hG hσ).comp_sub_left T).aestronglyMeasurable.mul
      inverseBumpKernel_integrable.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine Eventually.of_forall (fun u => ?_)
    rw [norm_mul]
    have h1 := norm_dampedIndicator_le hG (le_of_lt hσ) (T - u)
    have h2 : |T - u| ≤ |T| + |u| := abs_sub _ _
    have h3 : 0 ≤ ‖inverseBumpKernel u‖ := norm_nonneg _
    have h4 : (0 : ℝ) ≤ L := L.coe_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]
  · exact (inverseBumpKernel_integrable.norm.const_mul _).add
      (abs_mul_norm_kernel_integrable.const_mul _)
  · refine Eventually.of_forall (fun u => ?_)
    exact (((continuous_dampedIndicator G (T - u)).tendsto 0).mono_left
      nhdsWithin_le_nhds).mul_const _

theorem tendsto_bump_fourier_laplace_zero (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re}) (T : ℝ) :
    Tendsto (fun σ : ℝ => ∫ ξ : ℝ, complexBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (σ + 2 * π * ξ * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, complexBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I))) := by
  set K : Set ℂ := (fun z : ℝ × ℝ => (z.1 : ℂ) + 2 * π * z.2 * Complex.I) ''
    (Set.Icc 0 1 ×ˢ tsupport complexBump) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod complexBump_hasCompactSupport).image (by fun_prop)
  have hKs : K ⊆ {s : ℂ | 0 ≤ s.re} := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz.1.1
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hF.mono hKs)
  have hLineContinuous : ∀ σ : ℝ, 0 ≤ σ → Continuous (fun ξ : ℝ => F (σ + 2 * π * ξ * Complex.I)) :=
    fun σ hσ => hF.comp_continuous (by fun_prop) (fun ξ => by simpa using hσ)
  have hint : Integrable (fun ξ : ℝ => B * ‖complexBump ξ‖) :=
    bumpSchwartz.integrable.norm.const_mul B
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => B * ‖complexBump ξ‖)
    ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact ((complexBump_continuous.mul (by fun_prop)).mul
      (hLineContinuous σ (le_of_lt hσ))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
    refine Eventually.of_forall (fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have he : (2 * π * (T * ξ) * Complex.I : ℂ).re = 0 := by simp
    rw [he, Real.exp_zero, mul_one]
    by_cases hξ : ξ ∈ tsupport complexBump
    · have hm : (σ : ℂ) + 2 * π * ξ * Complex.I ∈ K :=
        ⟨(σ, ξ), ⟨⟨le_of_lt hσ.1, le_of_lt hσ.2⟩, hξ⟩, rfl⟩
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB _ hm) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hξ]
      simp
  · refine Eventually.of_forall (fun ξ => ?_)
    refine Tendsto.const_mul _ ?_
    have hmem : ((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I ∈ {s : ℂ | 0 ≤ s.re} := by simp
    have hc := (hF _ hmem).tendsto
    have hLineTendsto : Tendsto (fun σ : ℝ => (σ : ℂ) + 2 * π * ξ * Complex.I) (𝓝[>] 0)
        (𝓝[{s : ℂ | 0 ≤ s.re}] (((0 : ℝ) : ℂ) + 2 * π * ξ * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simpa using le_of_lt hσ
    have h := hc.comp hLineTendsto
    simp only [Complex.ofReal_zero, zero_add] at h
    exact h

theorem conv_damped_eq_boundary_fourier (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hLaplace : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t)) (T : ℝ) :
    ∫ u : ℝ, dampedPositiveExtension G 0 (T - u) * inverseBumpKernel u =
      ∫ ξ : ℝ, complexBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
        F (2 * π * ξ * Complex.I) := by
  refine tendsto_nhds_unique (tendsto_conv_dampedIndicator_zero hG T) ?_
  refine (tendsto_bump_fourier_laplace_zero hF T).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (damped_convolution_eq_laplace_integral hG hLaplace hσ T).symm

theorem tendsto_bump_fourier_atTop_zero (F : ℂ → ℂ) :
    Tendsto (fun T : ℝ => ∫ ξ : ℝ, complexBump ξ * Complex.exp (2 * π * (T * ξ) * Complex.I) *
      F (2 * π * ξ * Complex.I)) atTop (𝓝 0) := by
  have h := (Real.tendsto_integral_exp_smul_cocompact
    (fun ξ : ℝ => complexBump ξ * F (2 * π * ξ * Complex.I))).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  refine h.congr (fun T => ?_)
  simp only [Function.comp_apply]
  congr 1
  funext ξ
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  push_cast
  ring_nf

end ZeroEstimates
