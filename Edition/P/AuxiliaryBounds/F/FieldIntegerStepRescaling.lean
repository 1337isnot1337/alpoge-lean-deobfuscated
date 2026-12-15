/- Reading edition
Field version showing rational elements scale linearly and admit nearby integer-step
approximations of rescaled elements with controlled support, first moment and height.
-/

module
public import P.AuxiliaryBounds.D.DiscreteInterleavedApproximation
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.AuxiliaryBounds.G.GridApproximationOfRationalPoints

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsRat.smul4 {w : Setup2 L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := by
  exact hy.smul ξ

theorem is_integer_step_ceil_of_unit_step {w : Setup2 L} {z : w.W.M.F} {R' : ℝ} (h : IsDiscreteBounded z 1 R') : LocalModels.IsIntegerStep z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem exists_integer_step_approx_smul_of_rat (w : Setup2 L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.isFiniteBasic z ∧ LocalModels.IsIntegerStep z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.mean2| ≤ 2 ∧
      w.negativeDegreeIntegral z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have hLNonneg : (0 : ℝ) ≤ l := by linarith
  have hRNonneg : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 := hy.range.1
    have h2 := hy.range.2 (-R) (by linarith)
    rw [h1] at h2
    have h3 := congrArg (FiniteRankModel.size2 (M := w.W.M)) h2
    rw [FiniteRankModel.dim_bot, FiniteRankModel.dim_top, w.W.mass] at h3
    simp at h3
  have hy' := IsRat.smul4 hy l.toNNReal
  rw [Real.coe_toNNReal _ hLNonneg] at hy'
  obtain ⟨z, hf, hm, hD, hd, hZSpec, -⟩ := exists_discrete_interleaved_approx w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, is_integer_step_ceil_of_unit_step hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg hLNonneg hRNonneg
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end ZeroEstimates.Field.Quantitative2
