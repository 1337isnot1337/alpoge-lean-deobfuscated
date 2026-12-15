/- Reading edition
Uses convolution error estimates and kernel tail decay to bound a Lipschitz function
eventually when its Laplace transform extends continuously to the closed right half-plane.
-/

module

public import P.ZeroEstimates.B.BoundaryLaplaceFourierConvolutionLimit

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

noncomputable def kernelAbsoluteFirstMoment : ℝ := ∫ u : ℝ, |u| * ‖inverseBumpKernel u‖

theorem kernel_absolute_first_moment_nonneg : 0 ≤ kernelAbsoluteFirstMoment :=
  integral_nonneg (fun u => by positivity)

theorem ae_measurable_shifted_damped_function (hG : LipschitzOnWith L G (Set.Ici 0))
    (σ T : ℝ) : AEStronglyMeasurable (fun u : ℝ => dampedPositiveExtension G σ (T - u)) volume := by
  have he : (fun u : ℝ => dampedPositiveExtension G σ (T - u)) = Set.indicator (Set.Iio T)
      (fun u : ℝ => (G (T - u) : ℂ) * Complex.exp (-(σ : ℂ) * ((T - u : ℝ) : ℂ))) := by
    funext u
    simp only [dampedPositiveExtension, Set.indicator, Set.mem_Ioi, Set.mem_Iio, sub_pos]
  rw [he, aestronglyMeasurable_indicator_iff measurableSet_Iio]
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iio
  have hc : ContinuousOn (fun u : ℝ => G (T - u)) (Set.Iio T) :=
    hG.continuousOn.comp (by fun_prop) (fun u hu => by
      simp only [Set.mem_Ici, sub_nonneg]
      exact le_of_lt hu)
  exact (Complex.continuous_ofReal.comp_continuousOn hc).mul (by fun_prop)

theorem integrable_shifted_mul_kernel (hG : LipschitzOnWith L G (Set.Ici 0))
    (T : ℝ) : Integrable (fun u : ℝ => dampedPositiveExtension G 0 (T - u) * inverseBumpKernel u) := by
  refine ((inverseBumpKernel_integrable.norm.const_mul (|G 0| + L * |T|)).add
    (abs_mul_norm_kernel_integrable.const_mul (L : ℝ))).mono'
    ((ae_measurable_shifted_damped_function hG 0 T).mul
      inverseBumpKernel_integrable.aestronglyMeasurable) (Eventually.of_forall (fun u => ?_))
  rw [norm_mul]
  have h1 := norm_dampedIndicator_le hG le_rfl (T - u)
  have h2 : |T - u| ≤ |T| + |u| := abs_sub _ _
  have h3 : 0 ≤ ‖inverseBumpKernel u‖ := norm_nonneg _
  have h4 : (0 : ℝ) ≤ L := L.coe_nonneg
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

theorem norm_sub_convolution_le (hG : LipschitzOnWith L G (Set.Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) :
    ‖(G T : ℂ) - ∫ u : ℝ, dampedPositiveExtension G 0 (T - u) * inverseBumpKernel u‖ ≤
      L * kernelAbsoluteFirstMoment + (|G 0| + L * T) * ∫ u in Set.Ici T, ‖inverseBumpKernel u‖ := by
  have hk := inverseBumpKernel_integrable
  have hg0 := integrable_shifted_mul_kernel hG T
  have hGAsIntegral : (G T : ℂ) = ∫ u : ℝ, (G T : ℂ) * inverseBumpKernel u := by
    rw [integral_const_mul, integral_inverseBumpKernel_eq_one, mul_one]
  have hb : Integrable (fun u : ℝ => (L : ℝ) * (|u| * ‖inverseBumpKernel u‖) +
      (|G 0| + L * T) * Set.indicator (Set.Ici T) (fun u => ‖inverseBumpKernel u‖) u) :=
    (abs_mul_norm_kernel_integrable.const_mul _).add
      ((hk.norm.indicator measurableSet_Ici).const_mul _)
  have hIntegralBound : ∫ u : ℝ, ((L : ℝ) * (|u| * ‖inverseBumpKernel u‖) +
      (|G 0| + L * T) * Set.indicator (Set.Ici T) (fun u => ‖inverseBumpKernel u‖) u) =
      L * kernelAbsoluteFirstMoment + (|G 0| + L * T) * ∫ u in Set.Ici T, ‖inverseBumpKernel u‖ := by
    rw [integral_add (abs_mul_norm_kernel_integrable.const_mul _)
      ((hk.norm.indicator measurableSet_Ici).const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_Ici, kernelAbsoluteFirstMoment]
  rw [← hIntegralBound, hGAsIntegral, ← integral_sub (hk.const_mul _) hg0]
  refine norm_integral_le_of_norm_le hb (Eventually.of_forall (fun u => ?_))
  rw [← sub_mul, norm_mul]
  have hφ : 0 ≤ ‖inverseBumpKernel u‖ := norm_nonneg _
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  by_cases hu : u < T
  · have hpos : T - u ∈ Set.Ioi (0 : ℝ) := by simpa using hu
    have hnot : u ∉ Set.Ici T := by simpa using hu
    rw [Set.indicator_of_notMem hnot]
    simp only [dampedPositiveExtension, Set.indicator_of_mem   hpos, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, mul_one, mul_zero, add_zero]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hd := hG.dist_le_mul T hT (T - u) (le_of_lt hpos)
    rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel] at hd
    calc |G T - G (T - u)| * ‖inverseBumpKernel u‖ ≤     (L * |u|) * ‖inverseBumpKernel u‖ :=
          mul_le_mul_of_nonneg_right hd hφ
      _ = L * (|u| * ‖inverseBumpKernel u‖) := by ring
  · have hnpos : T - u ∉ Set.Ioi (0 : ℝ) := by simpa using not_lt.1 hu
    have hmem : u ∈ Set.Ici T := by simpa using not_lt.1 hu
    rw [Set.indicator_of_mem hmem]
    simp only [dampedPositiveExtension, Set.indicator_of_notMem hnpos, sub_zero, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := abs_le_of_lipschitz_on_nonneg hG hT
    have h2 : 0 ≤ (L : ℝ) * (|u| * ‖inverseBumpKernel     u‖) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hφ]

theorem affine_mul_kernel_tail_tendsto_zero (a b : ℝ) :
    Tendsto (fun T : ℝ => (a + b * T) * ∫ u in Set.Ici T, ‖inverseBumpKernel u‖) atTop (𝓝 0) := by
  have hm := abs_mul_norm_kernel_integrable
  have htail : Tendsto (fun T : ℝ => ∫ u in Set.Ici T, |u| * ‖inverseBumpKernel u‖) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
      (F := fun T u => Set.indicator (Set.Ici T) (fun u : ℝ => |u| * ‖inverseBumpKernel u‖) u)
      (f := fun _ => (0 : ℝ)) (fun u => |u| * ‖inverseBumpKernel u‖)
      (Eventually.of_forall (fun T => (hm.indicator measurableSet_Ici).aestronglyMeasurable))
      (Eventually.of_forall (fun T => Eventually.of_forall (fun u => by
        rw [Real.norm_eq_abs]
        by_cases hu : u ∈ Set.Ici T
        · rw [Set.indicator_of_mem hu, abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hu, abs_zero]
          positivity))) hm
      (Eventually.of_forall (fun u => tendsto_const_nhds.congr' ((eventually_gt_atTop u).mono
        (fun T hT => by
          have hu : u ∉ Set.Ici T := by simpa using hT
          exact (Set.indicator_of_notMem hu _).symm))))
    simp only [integral_zero] at h
    refine h.congr (fun T => ?_)
    rw [integral_indicator measurableSet_Ici]
  refine squeeze_zero_norm' ?_ (by simpa using htail.const_mul (|a| + |b|))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hI : 0 ≤ ∫ u in Set.Ici T, ‖inverseBumpKernel u‖ := setIntegral_nonneg measurableSet_Ici
    (fun u _ => norm_nonneg _)
  have hTailMoment : T * ∫ u in Set.Ici T, ‖inverseBumpKernel u‖ ≤ ∫ u in Set.Ici T, |u| * ‖inverseBumpKernel u‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (inverseBumpKernel_integrable.norm.integrableOn.const_mul T)
      hm.integrableOn measurableSet_Ici (fun u hu => ?_)
    have hu' : T ≤ u := hu
    rw [abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hu' (norm_nonneg _)
  have hab : |a + b * T| ≤ (|a| + |b|) * T := by
    have := abs_add_le a (b * T)
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at this
    nlinarith [abs_nonneg a]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hI]
  calc |a + b * T| * ∫ u in Set.Ici T, ‖inverseBumpKernel u‖
      ≤ ((|a| + |b|) * T) * ∫ u in Set.Ici T, ‖inverseBumpKernel u‖ :=
        mul_le_mul_of_nonneg_right hab hI
    _ = (|a| + |b|) * (T * ∫ u in Set.Ici T, ‖inverseBumpKernel u‖) := by ring
    _ ≤ (|a| + |b|) * ∫ u in Set.Ici T, |u| * ‖inverseBumpKernel u‖ :=
        mul_le_mul_of_nonneg_left hTailMoment (by positivity)

theorem eventually_abs_le_kernel_moment_add (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (hLaplace : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, |G T| ≤ L * kernelAbsoluteFirstMoment + ε := by
  have hR := (tendsto_bump_fourier_atTop_zero F).norm
  have ht := affine_mul_kernel_tail_tendsto_zero |G 0| (L : ℝ)
  rw [norm_zero] at hR
  filter_upwards [eventually_ge_atTop (0 : ℝ), hR.eventually (eventually_lt_nhds (half_pos hε)),
    ht.eventually (eventually_lt_nhds (half_pos hε))] with T hT h1 h2
  have hD := norm_sub_convolution_le hG hT
  rw [conv_damped_eq_boundary_fourier hG hF hLaplace T] at hD
  have hNormSubLe := norm_sub_norm_le (G T : ℂ) (∫ ξ : ℝ, complexBump ξ *
    Complex.exp (2 * π * (T * ξ) * Complex.I) * F (2 * π * ξ * Complex.I))
  rw [Complex.norm_real, Real.norm_eq_abs] at hNormSubLe
  linarith

end ZeroEstimates
