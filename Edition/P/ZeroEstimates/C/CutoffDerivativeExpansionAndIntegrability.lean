/- Reading edition
Expands the cutoff derivative at zero into three decaying exponentials with integral 4,
proves integrability of its product with linearly bounded continuous functions on
half-lines, and bounds the shifted deviation linearly.
-/

module

public import P.ZeroEstimates.P.PrimeLogExcessAndKernelTailBounds
public import P.ZeroEstimates.P.PrimeIntegralDerivativeAndLaplace

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology Set

theorem cutoff_deriv_zero_eq_exp_combo {u : ℝ} (hu : 0 ≤ u) :
    cutoffDeriv 0 u = 12 * rexp (-(1 * u)) - 24 * rexp (-(2 * u)) + 12 * rexp (-(3 * u)) := by
  have h1 : 0 ≤ 1 - rexp (-u) := by
    have := Real.exp_le_one_iff.2 (by linarith : -u ≤ 0)
    linarith
  have e1 : rexp (-(1 * u)) = rexp (-u) ^ 1 := by exact_mod_cast exp_neg_nat_mul_eq_pow 1 u
  have e2 : rexp (-(2 * u)) = rexp (-u) ^ 2 := by exact_mod_cast exp_neg_nat_mul_eq_pow 2 u
  have hExpNegTriple : rexp (-(3 * u)) = rexp (-u) ^ 3 := by exact_mod_cast exp_neg_nat_mul_eq_pow 3 u
  simp only [cutoffDeriv, zero_sub, max_eq_left h1, e1, e2, hExpNegTriple]
  ring

theorem sum_exp_eq_cutoff_deriv_zero {u : ℝ} (hu : 0 ≤ u) :
    (∑ k : Fin 3, (![12, -24, 12] : Fin 3 → ℝ) k * rexp (-(![1, 2, 3] : Fin 3 → ℝ) k * u)) =
      cutoffDeriv 0 u := by
  rw [cutoff_deriv_zero_eq_exp_combo hu, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_mul]
  ring

theorem integral_cutoff_deriv_zero : ∫ u in Ioi (0 : ℝ), cutoffDeriv 0 u = 4 := by
  have hE : ∀ σ : ℝ, 0 < σ →
      Integrable (fun u : ℝ => rexp (-(σ * u))) (volume.restrict (Ioi 0)) :=
    fun σ hσ => integrable_on_exp_neg_mul_ioi hσ
  rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => cutoff_deriv_zero_eq_exp_combo (le_of_lt hu),
    integral_add, integral_sub]
  · simp only [integral_const_mul, integral_exp_neg_mul_ioi (by norm_num : (0 : ℝ) < 1),
      integral_exp_neg_mul_ioi (by norm_num : (0 : ℝ) < 2),
      integral_exp_neg_mul_ioi (by norm_num : (0 : ℝ) < 3)]
    norm_num
  all_goals first
    | exact (hE _ (by norm_num)).const_mul _
    | exact ((hE _ (by norm_num)).const_mul _).sub ((hE _ (by norm_num)).const_mul _)

theorem integrable_on_cutoff_deriv_mul (T : ℝ) {t A B : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : Continuous f) (hfb : ∀ v, 0 ≤ v → |f v| ≤ A + B * v) :
    IntegrableOn (fun v => cutoffDeriv T v * f v) (Ioi t) := by
  have hc := continuous_cutoffDeriv T
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi ht)
  refine (((integrable_on_exp_neg_mul_ioi one_pos).const_mul (12 * rexp T * A)).add
    ((integrable_on_mul_exp_neg_mul one_pos).const_mul (12 * rexp T * B))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hWitness
  have hv' : (0 : ℝ) < v := hWitness
  obtain ⟨d0, d1⟩ := cutoffDeriv_nonneg_le T v
  have hfv := hfb v hv'.le
  have hAB : 0 ≤ A + B * v := (abs_nonneg _).trans hfv
  have hex : rexp (T - v) = rexp T * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg d0]
  simp only [Pi.add_apply, one_mul]
  calc cutoffDeriv T v * |f v| ≤ (12 * rexp (T - v)) * (A + B * v) :=
        mul_le_mul d1 hfv (abs_nonneg _) (by positivity)
    _ = 12 * rexp T * A * rexp (-v) + 12 * rexp T * B * (v * rexp (-v)) := by rw [hex]; ring

theorem abs_add_integrated_deviation_le {v : ℝ} (hWitness : 0 ≤ v) :
    |v + logPrimeErrorPrimitive v| ≤ 0 + 2 * v := by
  have h := abs_primeIntegral_le_abs v
  rw [abs_of_nonneg hWitness] at h
  calc |v + logPrimeErrorPrimitive v| ≤ |v| + |logPrimeErrorPrimitive v| := abs_add_le _ _
    _ ≤ 0 + 2 * v := by rw [abs_of_nonneg hWitness]; linarith

end ZeroEstimates
