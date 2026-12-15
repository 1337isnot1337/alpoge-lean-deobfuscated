/- Reading edition
Shows truncation at any nonnegative real level preserves the finite basic property of a
filtration.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.FiniteBasic2

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem is_integer_step_truncate (y : h.W.M.F) {R : ℕ} (hy : LocalModels.IsIntegerStep y R) (b : ℕ) : LocalModels.IsIntegerStep (y.truncate2 (b : ℝ≥0)) b := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [Filtration2.step_truncate, NNReal.coe_natCast]
    have hca : a ≤ ((⌈a⌉ : ℤ) : ℝ) := Int.le_ceil a
    by_cases h1 : a ≤ -(b : ℝ)
    · have h2 : ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := by
        have : ⌈a⌉ ≤ -(b : ℤ) := Int.ceil_le.2 (by push_cast; exact h1)
        exact_mod_cast this
      simp [h1, h2]
    · have h4 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := not_le.2 (by have := not_le.1 h1; linarith)
      by_cases h3 : a ≤ (b : ℝ)
      · have h5 : ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := by
          have : ⌈a⌉ ≤ (b : ℤ) := Int.ceil_le.2 (by push_cast; exact h3)
          exact_mod_cast this
        simp [h1, h3, h4, h5, hy.1 a]
      · have h5 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := not_le.2 (by have := not_le.1 h3; linarith)
        simp [h1, h3, h4, h5]
  · simp [Filtration2.step_truncate]
  · rw [Filtration2.step_truncate]
    simp only [NNReal.coe_natCast]
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 (by linarith))]

theorem isFiniteBasic_truncate2 (y : h.W.M.F) (hy : h.isFiniteBasic y) (c : ℝ≥0) : h.isFiniteBasic (y.truncate2 c) := by
  refine ⟨?_, fun a => ?_⟩
  · refine ((hy.1.insert ⊤).insert ⊥).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [Filtration2.step_truncate]
    split_ifs
    · simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · simp
  · rw [Filtration2.step_truncate]
    split_ifs
    · exact SubmoduleModel.Generated.gen h.W.top_mem_basicSubs
    · exact hy.2 a
    · exact SubmoduleModel.Generated.bot Unit

end ZetaTheory.GridApproximation.Scatter.FiniteBasic2
