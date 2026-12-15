/- Reading edition
Shows rational elements scale under nonnegative multiplication and admit nearby
integer-step approximations of a rescaled element with controlled support, moment and
degree.
-/

module
public import P.AuxiliaryBounds.F.FiltrationInterleavingAndDiscretization
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.AuxiliaryBounds.G.GridApproximationOfRationalPoints

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A}

theorem IsRat.smul4 {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) (ξ : ℝ≥0) :
    IsRat d (ξ • y) (ξ * R) (ξ * B) := by
  refine ⟨hy.fin.smul ξ, by rw [Filtration2.degree_smul, hy.mean, mul_zero], hy.range.smul ξ, ?_⟩
  have h := d.D_smul_translate ξ 0 y
  rw [Filtration2.translate_zero] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left hy.ht ξ.2

theorem isIntegerStep_of_discreteBounded {z : A.M.F} {R' : ℝ} (h : IsDiscreteBounded z 1 R') : LocalModels.IsIntegerStep z ⌈R'⌉₊ := by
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

theorem exists_integer_step_approx (hA : d.DegreeEstimates 2000) {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) {l : ℝ}
    (hl : 1 ≤ l) :
    ∃ (z : A.M.F) (N : ℕ), A.isFiniteBasic z ∧ LocalModels.IsIntegerStep z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.mean2| ≤ 2 ∧
      d.D z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have hLNonneg : (0 : ℝ) ≤ l := by linarith
  have hy' := ZeroEstimates.IsRat.smul4 hy l.toNNReal
  rw [Real.coe_toNNReal _ hLNonneg] at hy'
  obtain ⟨z, hf, hm, hD, hd, hZBound, -⟩ := exists_discrete_interleaved_approx hA hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, isIntegerStep_of_discreteBounded hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg hLNonneg (AuxiliaryTheory.PrimeCoordinates.ForwardStep.IsRat.radius_nonneg3 hy)
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end ZeroEstimates
