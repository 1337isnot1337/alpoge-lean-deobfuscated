/- Reading edition
Defines the weight p raised to the residue degree minus one and proves that simultaneous
nonnegative scaling preserves opposition and cancellation on filtration steps.
-/

module
public import P.ZeroEstimates.P.PrimePowerModulusAdmissibility
public import P.ZeroEstimates.R.ResidueCardinalityLogDecomposition

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PairedCapData.ReductionScaling

open AuxiliaryTheory MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def placeBelow (p : Place2 L) : ℝ≥0 := (((p.1.P : ℕ) ^ (residueDegree3 p - 1) : ℕ) : ℝ≥0)

theorem coe_primePowerWeight (p : Place2 L) : (placeBelow p : ℝ) = residuePrimePower p := by
  simp [placeBelow, residuePrimePower, underlyingPrime]

theorem one_le_primeNormPower (p : Place2 L) : 1 ≤ residuePrimePower p := (PrimeBounds4.residue_card_log_split p).1

theorem smul_box_eq_zero {L' : Type} [CompleteValuedLattice L'] {x x' : Filtration2 L'} (h : Filtration2.IsOpposite x x') (t : ℝ≥0) :
    Filtration2.IsOpposite (t • x) (t • x') := by
  unfold Filtration2.IsOpposite at *
  rw [← smul_box, h, MetricCone.smul_zero2]

theorem compatible_smul {L' : Type} [CompleteValuedLattice L'] {x x' z : Filtration2 L'} (h : Filtration2.CancelsOnSteps x x' z) (t : ℝ≥0) :
    Filtration2.CancelsOnSteps (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold Filtration2.IsCellSplit at *
  rw [inner_smul_right2, inner_smul_right2, ← mul_add, h', mul_zero]

theorem le_of_sq_le_sq_of_nonneg3 {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) : a ≤ B := by
  nlinarith

end ZeroEstimates.Field.Quantitative2.LowerBound.PairedCapData.ReductionScaling
