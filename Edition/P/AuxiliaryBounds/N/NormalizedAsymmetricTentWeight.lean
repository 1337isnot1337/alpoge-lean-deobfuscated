/- Reading edition
Defines an asymmetric tent function bounded between zero and one half, identifies its
rescaling with a weight, and confines the associated interval to [l/2,2l].
-/

module
public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

def normalizedTent (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem normalized_tent_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ normalizedTent η x :=
  div_nonneg (le_max_right _ _) hη.le

theorem normalized_tent_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : normalizedTent η x ≤ 1 / 2 := by
  unfold normalizedTent
  rw [div_le_iff₀ hη]
  have h1 := min_le_left (1 + η / 2 - x) (2 * x - 2 + η / 2)
  have h2 := min_le_right (1 + η / 2 - x) (2 * x - 2 + η / 2)
  apply max_le <;> linarith

theorem normalized_tent_eq_zero_outside {η x : ℝ} (h : x ≤ 1 - η / 4 ∨ 1 + η / 2 ≤ x) : normalizedTent η x = 0 := by
  unfold normalizedTent
  have : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := by
    rcases h with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  rw [max_eq_right this, zero_div]

theorem weight_eq_scaled_normalized_tent {η l : ℝ} (hη : 0 < η) (hl : 0 < l) (μ : ℝ) :
    (PrimeCoordinates.energy η l μ : ℝ) = η * l * normalizedTent η (μ / l) := by
  unfold PrimeCoordinates.energy normalizedTent PrimeCoordinates.hi2 PrimeCoordinates.lo
  rw [Real.coe_toNNReal']
  have e1 : l * (1 + η / 2) - μ = l * (1 + η / 2 - μ / l) := by field_simp
  have e2 : 2 * μ - 2 * (l * (1 - η / 4)) = l * (2 * (μ / l) - 2 + η / 2) := by field_simp; ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ hl.le]
  have hMaxEq : max (l * min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 =
      l * max (min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 := by
    rw [mul_max_of_nonneg _ _ hl.le, mul_zero]
  rw [hMaxEq]
  field_simp

theorem weight_interval_subset_half_double {η l : ℝ} (hEtaPos9 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) :
    PrimeCoordinates.joinShiftedUnit η l ⊆ Set.Icc (l / 2) (2 * l) := by
  intro μ hμ
  simp only [PrimeCoordinates.joinShiftedUnit, PrimeCoordinates.lo, PrimeCoordinates.hi2, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

end ZeroEstimates
