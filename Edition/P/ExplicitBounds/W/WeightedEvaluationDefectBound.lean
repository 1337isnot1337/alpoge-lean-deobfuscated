/- Reading edition
Sums successive degree inequalities and reindexes filtration steps to bound
logarithmically weighted evaluation defects over any finite set of primes.
-/

import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.Auxiliary.G.GlobalBoundsForZeroEvaluationDefects
import P.Auxiliary.I.IntegralEvaluationAndFiltrationNorms
import P.Auxiliary.S.SectionReductionAndDegreeEstimates

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ}

private theorem sum_degree_range_eq_Ioc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

private theorem weighted_step_defect_le (E : IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) (s : Finset Nat.Primes)
    (e : ℕ) :
    ∑ ℓ ∈ s, A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.product_le_sections e) - d.deg (E.product_le_sections (e + 1)) + d.deg ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) +
        4 * sizeLogCost (2 * e + 2) := by
  have word := generated_sections_of_finite_basic E.toData2 E.fin
  have part : ∑ ℓ ∈ s, A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1)) * Real.log ℓ ≤
      A.tau2 (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (summable_log_mul_localDefect (d.summable _ _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : discriminantSecondFactor (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [discriminantSecondFactor]
  have im : commutant_bound_of_pow_sub (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1)) =
      (E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e) := by
    simpa [hq] using IntegralEvaluation.eval_image_eq_step (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := EvaluationDefects.volume_eval_zero_le d (word (e + 1))
  have mul := EvaluationDefects.degree_zero_shift_le d (word e)
  have h₁ : sizeLogCost (e + 1 + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  have h₂ : sizeLogCost (2 * e + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  rw [DegreeTheory.volume3, EvaluationDefects.ker_eval_zero_sections_eq_shift E h₀, im] at ev
  linarith

theorem weighted_evaluation_defects_le (E : IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, EvaluationDefects.totalLocalDefect E ℓ * Real.log ℓ ≤ supportDefectBound d E := by
  have word := generated_sections_of_finite_basic E.toData2 E.fin
  have hq : discriminantSecondFactor (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [discriminantSecondFactor]
  have hFiberBound : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 := by
    simpa [hq] using IntegralEvaluation.supportFiltration_eval_boundedBy (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := d.adjustedD_eq_neg_sum (LocalPointData.triv A) (finite_basic_data_fiber E.toData2 E.fin (0, 1)) hFiberBound
  simp only [d.adjustedD_triv, d.adjustedDegree_triv] at hD
  have lhs : ∑ ℓ ∈ s, EvaluationDefects.totalLocalDefect E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.degree2),
      ∑ ℓ ∈ s, A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1)) * Real.log ℓ := by
    simp only [EvaluationDefects.totalLocalDefect, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  rw [supportDefectBound, lhs]
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · have hDFiberZero : d.D (E.eval2 (0, 1)) = 0 := by simp [hD, hR]
    simp only [hDFiberZero, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one : ∀ e ∈ Finset.range (2 * E.degree2),
      ∑ ℓ ∈ s, A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1)) * Real.log ℓ ≤
        (d.deg (E.product_le_sections e) - d.deg (E.product_le_sections (e + 1))) +
          d.deg ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) + 4 * sizeLogCost (4 * E.degree2) := fun e he => by
    have step := weighted_step_defect_le d E h₀ s e
    have hSizeCostLe : sizeLogCost (2 * e + 2) ≤ sizeLogCost (4 * E.degree2) := sizeLogCost_mono (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps : ∑ e ∈ Finset.range (2 * E.degree2), d.deg ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) =
      -d.D (E.eval2 (0, 1)) := by
    rw [sum_degree_range_eq_Ioc, hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have hEmptyBound := SupportReduction.degree_sections_lower_with_defects E d hR (e := 2 * E.degree2) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at hEmptyBound
  have top := d.nonpos _ (word 0)
  have hRBound := EvaluationDefects.tower_error_le hR (EvaluationDefects.one_le_height_of_totalRadius_pos E hR)
  linarith

end ArithBounds.LocalDegreeBounds
