/- Reading edition
Evaluates exponential integrals, proves the weighted cutoff has unit mass, and represents
the quartic kernel integral at exp(−b) as a weighted positive part integral.
-/

module

public import P.ZeroEstimates.Q.QuarticKernelAndCutoffFormulas

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem integral_exp_neg_mul_ioi {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in Ioi (0 : ℝ), rexp (-(σ * u)) = 1 / σ := by
  have h := integral_exp_mul_Ioi (neg_neg_of_pos hσ) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [h, neg_div_neg_eq]

theorem integrable_on_exp_neg_mul_ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ => rexp (-(σ * u))) (Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hσ

theorem integral_pos_part_cutoff_nonneg {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cutoff 0 u * rexp (-u)) =
      4 * rexp (-(1 * b)) / 1 ^ 2 - 12 * rexp (-(2 * b)) / 2 ^ 2 +
        12 * rexp (-(3 * b)) / 3 ^ 2 - 4 * rexp (-(4 * b)) / 4 ^ 2 := by
  have hI : ∀ σ : ℝ, 0 < σ →
      Integrable (fun t => max (t - b) 0 * rexp (-(σ * t))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => integrable_on_pos_part_mul_exp_neg hb hσ
  have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cutoff 0 u * rexp (-u)) =
      ∫ u in Ioi (0 : ℝ), (4 * (max (u - b) 0 * rexp (-(1 * u))) -
        12 * (max (u - b) 0 * rexp (-(2 * u))) + 12 * (max (u - b) 0 * rexp (-(3 * u))) -
        4 * (max (u - b) 0 * rexp (-(4 * u)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [cutoff_zero_mul_exp_neg_eq (le_of_lt hu)]
    ring
  rw [hc, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, real_laplace_shifted_ramp hb (by norm_num : (0 : ℝ) < 1),
      real_laplace_shifted_ramp hb (by norm_num : (0 : ℝ) < 2),
      real_laplace_shifted_ramp hb (by norm_num : (0 : ℝ) < 3),
      real_laplace_shifted_ramp hb (by norm_num : (0 : ℝ) < 4)]
    ring
  all_goals first
    | exact (hI _ (by norm_num)).const_mul _
    | exact ((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)
    | exact (((hI _ (by norm_num)).const_mul _).sub ((hI _ (by norm_num)).const_mul _)).add
        ((hI _ (by norm_num)).const_mul _)

theorem cutoff_exp_neg_integrable_mass_one :
    IntegrableOn (fun u => cutoff 0 u * rexp (-u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), cutoff 0 u * rexp (-u) = 1 := by
  have hE : ∀ σ : ℝ, 0 < σ → Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => integrable_on_exp_neg_mul_ioi hσ
  have hsum : Integrable (fun u : ℝ => 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u))) (volume.restrict (Ioi 0)) :=
    ((((hE 1 (by norm_num)).const_mul 4).sub ((hE 2 (by norm_num)).const_mul 12)).add
      ((hE 3 (by norm_num)).const_mul 12)).sub ((hE 4 (by norm_num)).const_mul 4)
  have heq : Set.EqOn (fun u : ℝ => 4 * rexp (-(1 * u)) - 12 * rexp (-(2 * u)) +
      12 * rexp (-(3 * u)) - 4 * rexp (-(4 * u))) (fun u => cutoff 0 u * rexp (-u)) (Ioi 0) :=
    fun u hu => (cutoff_zero_mul_exp_neg_eq (le_of_lt hu)).symm
  refine ⟨IntegrableOn.congr_fun hsum heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_sub, integral_add, integral_sub]
  · simp only [integral_const_mul, integral_exp_neg_mul_ioi (by norm_num : (0 : ℝ) < 1),
      integral_exp_neg_mul_ioi (by norm_num : (0 : ℝ) < 2),
      integral_exp_neg_mul_ioi (by norm_num : (0 : ℝ) < 3),
      integral_exp_neg_mul_ioi (by norm_num : (0 : ℝ) < 4)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)
    | exact (((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)).add
        ((hE _ (by norm_num)).const_mul _)

theorem integrable_on_pos_part_cutoff_exp (b : ℝ) :
    IntegrableOn (fun u => max (u - b) 0 * (cutoff 0 u * rexp (-u))) (Ioi 0) := by
  have hc := continuous_cutoff 0
  refine (((integrable_on_mul_exp_neg_mul one_pos).const_mul 4).add
    ((integrable_on_exp_neg_mul_ioi one_pos).const_mul (4 * |b|))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := cutoff_nonneg_le_four 0 u
  have he := Real.exp_pos (-u)
  have hm : max (u - b) 0 ≤ u + |b| := max_le (by linarith [neg_abs_le b])
    (by linarith [abs_nonneg b, show (0 : ℝ) < u from hu])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (mul_nonneg h0 he.le))]
  simp only [Pi.add_apply, one_mul]
  calc max (u - b) 0 * (cutoff 0 u * rexp (-u)) ≤ (u + |b|) * (4 * rexp (-u)) :=
        mul_le_mul hm (mul_le_mul_of_nonneg_right h4 he.le) (by positivity)
          (by linarith [le_of_lt (show (0 : ℝ) < u from hu), abs_nonneg b])
    _ = 4 * (u * rexp (-u)) + 4 * |b| * rexp (-u) := by ring

theorem quartic_integral_eq_cutoff_integral (b : ℝ) :
    quarticKernelIntegral (rexp (-b)) =
      ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cutoff 0 u * rexp (-u)) := by
  have e1 : rexp (-(1 * b)) = rexp (-b) ^ 1 := by exact_mod_cast exp_neg_nat_mul_eq_pow 1 b
  have e2 : rexp (-(2 * b)) = rexp (-b) ^ 2 := by exact_mod_cast exp_neg_nat_mul_eq_pow 2 b
  have hExpNegTriple : rexp (-(3 * b)) = rexp (-b) ^ 3 := by exact_mod_cast exp_neg_nat_mul_eq_pow 3 b
  have hExpNegQuadruple : rexp (-(4 * b)) = rexp (-b) ^ 4 := by exact_mod_cast exp_neg_nat_mul_eq_pow 4 b
  rcases le_or_gt 0 b with hb | hb
  · rw [integral_pos_part_cutoff_nonneg hb, integrated_kernel_eq_quartic_on_unit
      (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)), e1, e2, hExpNegTriple, hExpNegQuadruple]
    ring
  · obtain ⟨hwi, hw⟩ := cutoff_exp_neg_integrable_mass_one
    have h0 := integral_pos_part_cutoff_nonneg (le_refl (0 : ℝ))
    have hc : ∫ u in Ioi (0 : ℝ), max (u - b) 0 * (cutoff 0 u * rexp (-u)) =
        ∫ u in Ioi (0 : ℝ), (max (u - 0) 0 * (cutoff 0 u * rexp (-u)) +
          (-b) * (cutoff 0 u * rexp (-u))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu' : (0 : ℝ) < u := hu
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    rw [hc, integral_add (integrable_on_pos_part_cutoff_exp 0) (hwi.const_mul _),
      integral_const_mul, hw, h0, integrated_kernel_eq_const_add_log
      (Real.one_le_exp (by linarith)), Real.log_exp]
    norm_num

end ZeroEstimates
