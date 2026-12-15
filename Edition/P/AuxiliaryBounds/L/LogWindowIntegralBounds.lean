/- Reading edition
Bounds sums of integrals dominated by reciprocal indicators on intervals by total
logarithmic interval lengths, with supporting estimates for exponential windows, log of
β·eˢ, and log differences under multiplicative bounds.
-/

module
public import P.AuxiliaryBounds.L.LogGridIndicatorApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroEstimates
namespace LogWindowWeights

theorem sum_integral_le_log_window_lengths {S : Set ℝ} (hS : MeasurableSet S) {A : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ α, Measurable (f α)) {P₁ Q₁ P₂ Q₂ : ℝ} (u U v V : ℕ → ℝ) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hPLeQFirst : P₁ ≤ Q₁) (hPLeQSecond : P₂ ≤ Q₂) (hu : ∀ α < A, 0 < u α ∧ u α ≤ U α)
    (hWitness : ∀ α < A, 0 < v α ∧ v α ≤ V α)
    (hnn : ∀ α < A, ∀ μ ∈ S, 0 ≤ f α μ)
    (h1 : ∀ α < A, ∀ μ ∈ S, f α μ ≤ (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)
    (h2 : ∀ μ ∈ S, ∑ α ∈ Finset.range A, f α μ ≤ (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
        (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :
    ∑ α ∈ Finset.range A, ∫ μ in S, f α μ ≤ (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) +
      ∑ α ∈ Finset.range A, ((Real.log (U α) - Real.log (u α)) + (Real.log (V α) - Real.log (v α))) := by
  have hi : ∀ α ∈ Finset.range A, Integrable (fun μ => (Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) := fun α hα =>
    (integrable_indicator_one_div (hu α (Finset.mem_range.1 hα)).1).add (integrable_indicator_one_div (hWitness α (Finset.mem_range.1 hα)).1)
  have hG : Integrable (fun μ => (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
        (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :=
    ((integrable_indicator_one_div hP₁).add (integrable_indicator_one_div hP₂)).add (integrable_finset_sum _ hi)
  have hfi : ∀ α ∈ Finset.range A, Integrable (f α) (volume.restrict S) := by
    intro α hα
    have hα' := Finset.mem_range.1 hα
    refine Integrable.mono' ((((integrable_indicator_one_div (Q := Q₁) hP₁).add (integrable_indicator_one_div (Q := Q₂) hP₂)).add
      (integrable_indicator_one_div (Q := U α) (hu α hα').1)).add (integrable_indicator_one_div (Q := V α) (hWitness α hα').1)).integrableOn
      (hf α).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn α hα' μ hμ)]
    exact h1 α hα' μ hμ
  have hIntegrandNonneg : ∀ μ, 0 ≤ (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
        (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) := by
    intro μ
    refine add_nonneg (add_nonneg (indicator_one_div_nonneg hP₁ μ) (indicator_one_div_nonneg hP₂ μ)) (Finset.sum_nonneg ?_)
    intro α hα
    exact add_nonneg (indicator_one_div_nonneg (hu α (Finset.mem_range.1 hα)).1 μ)
      (indicator_one_div_nonneg (hWitness α (Finset.mem_range.1 hα)).1 μ)
  calc ∑ α ∈ Finset.range A, ∫ μ in S, f α μ = ∫ μ in S, ∑ α ∈ Finset.range A, f α μ :=
        (integral_finset_sum _ hfi).symm
    _ ≤ ∫ μ in S, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
          (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
          ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
            (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :=
        setIntegral_mono_on (integrable_finset_sum _ hfi) hG.integrableOn hS h2
    _ ≤ ∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
          (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
          ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
            (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :=
        setIntegral_le_integral hG (Filter.Eventually.of_forall hIntegrandNonneg)
    _ = _ := by
        have e1 : ∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
            (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
            ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) =
            (∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ)) +
            ∫ μ, ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) :=
          integral_add ((integrable_indicator_one_div (Q := Q₁) hP₁).add (integrable_indicator_one_div (Q := Q₂) hP₂))
            (integrable_finset_sum _ hi)
        have e2 : ∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ) =
            (∫ μ, (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ) +
              ∫ μ, (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ :=
          integral_add (integrable_indicator_one_div (Q := Q₁) hP₁) (integrable_indicator_one_div (Q := Q₂) hP₂)
        have hIntSumEq : ∫ μ, ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) =
            ∑ α ∈ Finset.range A, ∫ μ, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) := integral_finset_sum _ hi
        rw [e1, e2, integral_indicator_one_div hP₁ hPLeQFirst, integral_indicator_one_div hP₂ hPLeQSecond, hIntSumEq]
        congr 1
        refine Finset.sum_congr rfl fun α hα => ?_
        have hα' := Finset.mem_range.1 hα
        have hIntEq : ∫ μ, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) =
            (∫ μ, (Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ) +
              ∫ μ, (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ :=
          integral_add (integrable_indicator_one_div (hu α hα').1) (integrable_indicator_one_div (hWitness α hα').1)
        rw [hIntEq, integral_indicator_one_div (hu α hα').1 (hu α hα').2, integral_indicator_one_div (hWitness α hα').1 (hWitness α hα').2]

theorem card_mul_integral_le_sum_lengths {A : ℕ} (φ : ℝ → ℝ) (hφ : ∀ μ, 0 ≤ φ μ) (V : ℕ → ℝ) {W : ℝ}
    (hV : ∀ α < A, 0 ≤ V α) (hW : 0 ≤ W)
    (h : ∀ μ, A * φ μ ≤ ∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
      (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ Finset.range A, V α + W := by
  have hi : ∀ α ∈ Finset.range A, Integrable ((Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    fun α _ => integrable_indicator_one _
  have hD : Integrable (fun μ => ∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
      (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :=
    (integrable_finset_sum _ hi).add (integrable_indicator_one W)
  calc (A : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), φ μ = ∫ μ in Set.Ioi (0 : ℝ), (A : ℝ) * φ μ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (∑ α ∈ Finset.range A,
          (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
          (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => mul_nonneg (Nat.cast_nonneg _) (hφ μ))
          hD.integrableOn (Filter.Eventually.of_forall h)
    _ ≤ ∫ μ, (∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
          (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :=
        setIntegral_le_integral hD (Filter.Eventually.of_forall fun μ =>
          add_nonneg (Finset.sum_nonneg fun α _ => indicator_one_nonneg _ μ) (indicator_one_nonneg _ μ))
    _ = ∑ α ∈ Finset.range A, V α + W := by
        have e1 : ∫ μ, (∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
            (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) =
            (∫ μ, ∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ) +
              ∫ μ, (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
          integral_add (integrable_finset_sum _ hi) (integrable_indicator_one W)
        rw [e1, integral_finset_sum _ hi, integral_indicator_one2 hW]
        congr 1
        exact Finset.sum_congr rfl fun α hα => integral_indicator_one2 (hV α (Finset.mem_range.1 hα))

theorem mul_exp_within_ten_ninths {β' L s X : ℝ} (hβ' : 0 < β') (hX : β' * Real.exp L = X) (h1 : L - 1 / 10 ≤ s)
    (h2 : s ≤ L + 1 / 10) : 9 / 10 * X ≤ β' * Real.exp s ∧ β' * Real.exp s ≤ 10 / 9 * X := by
  have e : β' * Real.exp s = X * Real.exp (s - L) := by
    rw [← hX, mul_assoc, ← Real.exp_add]; ring_nf
  have hXPos : 0 < X := by rw [← hX]; positivity
  rw [e]
  constructor
  · have := nine_tenths_le_exp (show -(1 / 10) ≤ s - L by linarith)
    nlinarith
  · have := exp_le_ten_ninths (show s - L ≤ 1 / 10 by linarith)
    nlinarith

theorem log_mul_exp {β' : ℝ} (hβ' : 0 < β') (s : ℝ) : Real.log (β' * Real.exp s) = Real.log β' + s := by
  rw [Real.log_mul hβ'.ne' (Real.exp_pos s).ne', Real.log_exp]

theorem log_sub_log_le_of_lt_mul_exp {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y < x * Real.exp η) :
    Real.log y - Real.log x ≤ η := by
  have := Real.log_lt_log hy h
  rw [Real.log_mul hx.ne' (Real.exp_pos η).ne', Real.log_exp] at this
  linarith

end LogWindowWeights
end ZeroEstimates
