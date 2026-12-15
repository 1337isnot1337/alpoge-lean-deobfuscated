import P.Auxiliary.G.GaussianSteinIdentityAndErrorBounds

open MeasureTheory ProbabilityTheory AuxiliaryTheory Complex

namespace GaussianByParts

variable {μ : Measure ℝ} {c : ℝ}

/-- How far `μ` is from the identity `∫ x f = c ∫ f'` for the test function `f(x) = exp(isx)`. -/
noncomputable def defect (μ : Measure ℝ) (c s : ℝ) : ℂ :=
  ∫ x, (x : ℂ) * exp (s * x * I) ∂μ - c * (s * I) * charFun μ s

-- Project 01 · P.M26168 · lines 133–152 · adapted
/-- Differentiating under the integral sign produces the factor `x`. The identity trades it
back for `c`, up to the defect. -/
theorem charFun_deriv [IsProbabilityMeasure μ] (int : Integrable id μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s + I * defect μ c s) s := by
  have first : MemLp id (1 : ℕ) μ := by simpa using memLp_one_iff_integrable.2 int
  have slope := iteratedDeriv_charFun (t := s) first
  simp only [iteratedDeriv_one, pow_one] at slope
  refine ((contDiff_charFun first).differentiable (by simp) s).hasDerivAt.congr_deriv ?_
  rw [slope, defect]
  linear_combination (c * s * charFun μ s) * I_mul_I

-- Project 01 · P.M26168 · lines 154–169 · adapted
/-- Multiply by `exp(c s² / 2)`. The main terms cancel and only the defect is left. -/
theorem corrected_deriv [IsProbabilityMeasure μ] (int : Integrable id μ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => charFun μ t * exp (c * t ^ 2 / 2))
      (I * defect μ c s * exp (c * s ^ 2 / 2)) s := by
  have factor : HasDerivAt (fun t : ℝ => exp (c * t ^ 2 / 2)) (exp (c * s ^ 2 / 2) * (c * s)) s := by
    refine (((hasDerivAt_pow 2 (s : ℂ)).const_mul (c : ℂ)).div_const 2).cexp.comp_ofReal.congr_deriv ?_
    simp
    ring
  exact ((charFun_deriv (c := c) int s).mul factor).congr_deriv (by ring)

/-- A defect of size `K s²` costs at most `K |s|³ / 3`. -/
theorem distance [IsProbabilityMeasure μ] (int : Integrable id μ) (hc : 0 ≤ c) {K : ℝ}
    (small : ∀ s, ‖defect μ c s‖ ≤ K * s ^ 2) (s : ℝ) :
    ‖charFun μ s - exp (-(c * s ^ 2 / 2))‖ ≤ K * |s| ^ 3 / 3 := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (small 1)
  set E := Real.exp (c * s ^ 2 / 2) with hE
  have size (t : ℝ) : ‖exp (c * t ^ 2 / 2)‖ = Real.exp (c * t ^ 2 / 2) := by
    rw [Complex.norm_exp]
    norm_cast
  -- Follow the corrected function from 0 to s at constant speed.
  have path (t : ℝ) : HasDerivAt (fun t : ℝ => charFun μ (t * s) * exp (c * (t * s : ℝ) ^ 2 / 2) - 1)
      (s • (I * defect μ c (t * s) * exp (c * (t * s : ℝ) ^ 2 / 2))) t :=
    ((corrected_deriv int (t * s)).scomp t (hasDerivAt_mul_const s)).sub_const 1
  have speed (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖s • (I * defect μ c (t * s) * exp (c * (t * s : ℝ) ^ 2 / 2))‖ ≤ E * K * |s| ^ 3 * t ^ 2 := by
    have grow : Real.exp (c * (t * s) ^ 2 / 2) ≤ E := by
      rw [hE, Real.exp_le_exp]
      have : (t * s) ^ 2 ≤ s ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg s) (pow_le_one₀ ht.1 ht.2.le)
      linarith [mul_le_mul_of_nonneg_left this hc]
    rw [norm_smul, norm_mul, norm_mul, norm_I, one_mul, size, Real.norm_eq_abs]
    calc |s| * (‖defect μ c (t * s)‖ * Real.exp (c * (t * s) ^ 2 / 2))
        ≤ |s| * (K * (t * s) ^ 2 * E) := by gcongr; exact small _
      _ = _ := by rw [mul_pow, ← sq_abs s]; ring
  have bound := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (B := fun t => E * K * |s| ^ 3 * (t ^ 3 / 3))
    (fun t _ => (path t).continuousAt.continuousWithinAt) (fun t _ => (path t).hasDerivWithinAt)
    (by simp) (fun t => (((hasDerivAt_pow 3 t).div_const 3).const_mul _).congr_deriv
      (by norm_num)) speed (Set.right_mem_Icc.2 zero_le_one)
  simp only [one_mul, one_pow] at bound
  have undo : charFun μ s - exp (-(c * s ^ 2 / 2)) =
      (charFun μ s * exp (c * s ^ 2 / 2) - 1) * exp (-(c * s ^ 2 / 2)) := by
    rw [sub_mul, mul_assoc, ← exp_add]
    simp
  have shrink : ‖exp (-(c * s ^ 2 / 2) : ℂ)‖ = E⁻¹ := by
    rw [exp_neg, norm_inv, size]
  rw [undo, norm_mul, shrink, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact bound.trans_eq (by ring)

-- Project 01 · P.M26168 · lines 120–131 · adapted
/-- The real and imaginary parts of the defect are the errors for cosine and sine. -/
theorem defect_le [IsProbabilityMeasure μ] (int : Integrable id μ) {T : ℝ}
    (tests : ∀ f f' L, SteinTest f f' L → |∫ x, x * f x ∂μ - c * ∫ x, f' x ∂μ| ≤ L * T) (s : ℝ) :
    ‖defect μ c s‖ ≤ √2 * T * s ^ 2 := by
  have euler (x : ℝ) : exp (s * x * I) = (Real.cos (s * x) : ℂ) + (Real.sin (s * x) : ℂ) * I := by
    rw [exp_mul_I]; push_cast; rfl
  have wave (g : ℝ → ℝ) (hg : Integrable g μ) : ∫ x, (g x : ℂ) * exp (s * x * I) ∂μ =
      (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
    have hcos : Integrable (fun x => ((g x * Real.cos (s * x) : ℝ) : ℂ)) μ :=
      (hg.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => Real.abs_cos_le_one _)).ofReal
    have hsin : Integrable (fun x => ((g x * Real.sin (s * x) : ℝ) : ℂ)) μ :=
      (hg.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => Real.abs_sin_le_one _)).ofReal
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add hcos (hsin.mul_const I)]
    exact integral_congr_ae (.of_forall fun x => by simp only [euler]; push_cast; ring)
  have one := wave (fun _ => 1) (integrable_const 1)
  simp only [ofReal_one, one_mul] at one
  have cosine := tests _ _ _ (stein_test_cos.scale_transfer_props s)
  have sine := tests _ _ _ (stein_test_sin.scale_transfer_props s)
  simp only [mul_one, integral_const_mul, integral_neg] at cosine sine
  set A := ∫ x, x * Real.cos (s * x) ∂μ - c * (s * -∫ x, Real.sin (s * x) ∂μ) with hA
  set B := ∫ x, x * Real.sin (s * x) ∂μ - c * (s * ∫ x, Real.cos (s * x) ∂μ) with hB
  have parts : defect μ c s = A + B * I := by
    rw [defect, charFun_apply_real, one, wave (fun x => x) int, hA, hB]
    push_cast
    linear_combination -(c * s * (∫ x, Real.sin (s * x) ∂μ : ℝ)) * I_mul_I
  have hT : 0 ≤ s ^ 2 * T := (abs_nonneg _).trans cosine
  rw [parts, Complex.norm_add_mul_I]
  calc √(A ^ 2 + B ^ 2) ≤ √(2 * (s ^ 2 * T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        linarith [sq_le_sq' (abs_le.1 cosine).1 (abs_le.1 cosine).2,
          sq_le_sq' (abs_le.1 sine).1 (abs_le.1 sine).2]
    _ = √2 * T * s ^ 2 := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hT]; ring

theorem nearGaussian [IsProbabilityMeasure μ] (int : Integrable id μ) (hc : 0 ≤ c) {T : ℝ}
    (tests : ∀ f f' L, SteinTest f f' L → |∫ x, x * f x ∂μ - c * ∫ x, f' x ∂μ| ≤ L * T) (s : ℝ) :
    ‖charFun μ s - exp (-(c * s ^ 2 / 2))‖ ≤ √2 * T * |s| ^ 3 / 3 :=
  distance int hc (defect_le int tests) s

/-- With no error at all the characteristic function, and hence the measure, is Gaussian. -/
theorem isGaussian [IsProbabilityMeasure μ] {c : NNReal} (int : Integrable id μ)
    (tests : ∀ f f' L, SteinTest f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) :
    μ = gaussianReal 0 c := by
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have zero := nearGaussian int c.coe_nonneg (T := 0)
    (fun f f' L h => by rw [tests f f' L h, sub_self, abs_zero, mul_zero]) s
  rw [mul_zero, zero_mul, zero_div, norm_le_zero_iff, sub_eq_zero] at zero
  rw [zero, charFun_gaussianReal]
  congr 1
  push_cast
  ring

-- Added here. It applies the source's error bound for sums (P.M26168, lines 101–112).
/-- A sum of independent centred variables has a small error in every test. -/
theorem independentSum {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : J → Ω → ℝ} (moments : ∀ j, HasAllMoments ν (X j))
    (ind : iIndepFun X ν) (mean : ∀ j, ∫ ω, X j ω ∂ν = 0) (s : ℝ) :
    ‖charFun (ν.map fun ω => ∑ j, X j ω) s - exp (-((∑ j, ∫ ω, X j ω ^ 2 ∂ν : ℝ) * s ^ 2 / 2))‖ ≤
      √2 * (∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + (∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, |X j ω| ∂ν)) * |s| ^ 3 / 3 := by
  classical
  have total : HasAllMoments ν fun ω => ∑ j, X j ω := .sum2 _ fun j _ => moments j
  have meas := total.measurable_coe_real
  have : IsProbabilityMeasure (ν.map fun ω => ∑ j, X j ω) :=
    (Measure.isProbabilityMeasure_map_iff meas.aemeasurable).2 inferInstance
  have var (j : J) : 0 ≤ ∫ ω, X j ω ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
  refine nearGaussian ?_ (Finset.sum_nonneg fun j _ => var j) (fun f f' L h => ?_) s
  · exact (integrable_map_measure (by fun_prop) meas.aemeasurable).2 total.integrable2
  have free (j : J) : IndepFun (X j) (fun ω => ∑ i, X i ω - X j ω) ν := by
    have := (ind.indepFun_finsetSum_of_notMem (fun i => (moments i).measurable_coe_real)
      (Finset.notMem_erase j Finset.univ)).symm
    convert this using 2 with ω
    rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
  have hf := h.bdd.measurable_coe_real
  have hf' := h.derivativeRegularity.measurable_coe_real
  have error := h.val_sum_le_log_card moments var
    (fun j => by
      have rest := (total.sub2 (moments j)).measurable_coe_real
      have := ((free j).comp measurable_id hf).integral_fun_mul_eq_mul_integral
        (moments j).measurable_coe_real.aestronglyMeasurable (hf.comp rest).aestronglyMeasurable
      simpa [mean j] using this)
    (fun j => by
      have rest := (total.sub2 (moments j)).measurable_coe_real
      exact ((free j).comp (measurable_id.pow_const 2) hf').integral_fun_mul_eq_mul_integral
        ((moments j).measurable_coe_real.pow_const 2).aestronglyMeasurable
        (hf'.comp rest).aestronglyMeasurable)
  rwa [integral_map meas.aemeasurable (by fun_prop), integral_map meas.aemeasurable (by fun_prop)]

end GaussianByParts
