/- Reading edition
Defines the weight p^(f−1) attached to a prime pair, shows its real coercion matches the
norm power and is at least one, and proves scaling compatibility and a squared inequality
lemma.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.R.ResidueFieldCardinalityLogSplit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.PairedCapData.FrobeniusIterate

open AuxiliaryTheory MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def placeBelow (p : Place2 L) : ℝ≥0 := (((p.1.P : ℕ) ^ (residueDegree3 p - 1) : ℕ) : ℝ≥0)

theorem coe_primePowerWeight (p : Place2 L) : (placeBelow p : ℝ) = residuePrimePower p := by
  simp [placeBelow, residuePrimePower, underlyingPrime]

theorem one_le_primeNormPower (p : Place2 L) : 1 ≤ residuePrimePower p := (ResidueNorm.residue_card_log_split p).1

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

end ZeroEstimates.Field.Quantitative2.LowerBound.PairedCapData.FrobeniusIterate
