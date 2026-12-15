/- Reading edition
Shows that the clipped affine leaf function is bounded above by one, vanishes at zero and
preserves measurability under composition.
-/

module
public import P.ZeroEstimates.C.ClampedRampPartition

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace BandIndicatorLemmas

theorem sampleExp_eq_zero_of_far (A α : ℕ) (x : ℝ) : clippedAffineRamp A α x ≤ 1 := min_le_left _ _

theorem leftLeaf_zero (A α : ℕ) : clippedAffineRamp A α 0 = 0 := by
  unfold clippedAffineRamp
  rw [mul_zero, zero_sub, max_eq_right (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith), min_eq_right zero_le_one]

theorem measurable_left_leaf_comp (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => clippedAffineRamp A α (φ μ) := by
  unfold clippedAffineRamp
  exact measurable_const.min (((measurable_const.mul hφ).sub measurable_const).max measurable_const)

end BandIndicatorLemmas
end ZeroEstimates
