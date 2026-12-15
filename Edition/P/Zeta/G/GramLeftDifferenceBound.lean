/- Reading edition
Establishes a Lipschitz-type inequality bounding the absolute difference of two Gram
pairings in their first argument by the distance times the sum of norms from zero.
-/

module

public import P.Auxiliary.C.ConeMetricSpacesAndBoxSumsPart2

@[expose] public section

noncomputable section
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds
open AuxiliaryTheory AuxiliaryTheory.MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem abs_gram_sub_le_dist_mul_norms (x x' z : X) : |pairing2 x z - pairing2 x' z| ≤ dist x x' * (norm2 x + norm2 x' + norm2 z) := by
  have ha : 0 ≤ dist x 0 := dist_nonneg
  have hb : 0 ≤ dist x' 0 := dist_nonneg
  have hd : 0 ≤ dist x x' := dist_nonneg
  have he : dist x z ≤ dist x 0 + dist z 0 := (dist_triangle x 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hf : dist x' z ≤ dist x' 0 + dist z 0 := (dist_triangle x' 0 z).trans_eq (by rw [dist_comm (0 : X) z])
  have hDistZeroSqDiffLe : |dist x 0 ^ 2 - dist x' 0 ^ 2| ≤ dist x x' * (dist x 0 + dist x' 0) := by
    rw [show dist x 0 ^ 2 - dist x' 0 ^ 2 = (dist x 0 - dist x' 0) * (dist x 0 + dist x' 0) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' 0) (add_nonneg ha hb)
  have hDistZSqDiffLe : |dist x z ^ 2 - dist x' z ^ 2| ≤ dist x x' * (dist x z + dist x' z) := by
    rw [show dist x z ^ 2 - dist x' z ^ 2 = (dist x z - dist x' z) * (dist x z + dist x' z) by ring, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x x' z) (add_nonneg dist_nonneg dist_nonneg)
  have hsplit : pairing2 x z - pairing2 x' z = ((dist x 0 ^ 2 - dist x' 0 ^ 2) - (dist x z ^ 2 - dist x' z ^ 2)) / 2 := by
    simp only [pairing2, norm2]; ring
  obtain ⟨hExpLo, hExpHi⟩ := abs_le.mp hDistZeroSqDiffLe
  obtain ⟨hKLo, hKHi⟩ := abs_le.mp hDistZSqDiffLe
  have m1 := mul_le_mul_of_nonneg_left he hd
  have hMulLe := mul_le_mul_of_nonneg_left hf hd
  rw [hsplit, abs_le]
  simp only [norm2]
  constructor <;> nlinarith

end ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds

end
