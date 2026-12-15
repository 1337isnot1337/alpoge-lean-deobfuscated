/- Reading edition
Integer version bounding sums of Frobenius defects over shifts u + P·i by joint terms, and
producing a shift with integrated defect at most the averaged bound.
-/

module

public import P.AuxiliaryBounds.F.FiltrationCenteringAndStepBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

theorem sum_step_bounds_along_progression_le {k : ℕ} (D : Data2 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, frobeniusEvaluationDefect P (D.supportFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator 1 a + 2 * R * localDefect2 P (D.supportFiltration.step a) (u : ZMod P) q := by
  by_cases ha : a ∈ Set.Ioc (-(D.degree2 : ℝ)) D.degree2
  · rw [Set.indicator_of_mem ha]
    have h := sum_frobenius_defect_le P (D.supportFiltration.deg a) u hq (2 * R)
    push_cast at h
    have hr := growthRate_le_one (D.supportFiltration.step a)
    have hTwoQSqNonneg : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have hInt10 := local_defect_nonneg P (D.supportFiltration.deg a) (u : ZMod P) q
    have hsum : ∑ i : Fin q, frobeniusEvaluationDefect P (D.supportFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.degree2 : ℝ)) with h1 | h1
      · rw [step_eq_top_of_le_neg3 D h1]
        exact Finset.sum_eq_zero fun i _ => evaluationDefect_const_top P _ _
      · have h2 : (D.degree2 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [step_eq_bot_of_lt D h2]
        exact Finset.sum_eq_zero fun i _ => evaluationDefect_const_bot P _ _
    rw [hsum]
    positivity

theorem exists_progression_index_integral_le {k : ℕ} (D : Data2 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, frobeniusEvaluationDefect P (D.supportFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.degree2 + 2 * R * filtrationDefect P D.supportFiltration (u : ZMod P) q) / q := by
  have hQCastPos : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a => frobeniusEvaluationDefect P (D.supportFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) :=
    fun i => evaluationDefect_integrable P D.supportFiltration _ _
  have hIndicatorIntegrable : Integrable ((Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator 1 a :=
    hIndicatorIntegrable.const_mul _
  have hInt10 : Integrable fun a : ℝ => 2 * (R : ℝ) * localDefect2 P (D.supportFiltration.step a) (u : ZMod P) q :=
    (integrable_jetDefect P D.supportFiltration _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, frobeniusEvaluationDefect P (D.supportFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.degree2 + 2 * R * filtrationDefect P D.supportFiltration (u : ZMod P) q := by
    rw [← integral_finset_sum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, frobeniusEvaluationDefect P (D.supportFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator 1 a +
            2 * R * localDefect2 P (D.supportFiltration.step a) (u : ZMod P) q) :=
          integral_mono (integrable_finset_sum _ fun i _ => hint i) (hind.add hInt10)
            fun a => sum_step_bounds_along_progression_le P D u hq R a
      _ = 4 * q ^ 2 * D.degree2 + 2 * R * filtrationDefect P D.supportFiltration (u : ZMod P) q := by
          rw [integral_add hind hInt10, integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.degree2 := Nat.cast_nonneg _; linarith), filtrationDefect]
          ring
  have hUnivFinQNonempty : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hUnivFinQNonempty (f := fun i : Fin q =>
      ∫ a, frobeniusEvaluationDefect P (D.supportFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.degree2 + 2 * R * filtrationDefect P D.supportFiltration (u : ZMod P) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hQCastPos.ne']
      exact hsum)
  exact ⟨i, hi⟩

end ZeroEstimates
