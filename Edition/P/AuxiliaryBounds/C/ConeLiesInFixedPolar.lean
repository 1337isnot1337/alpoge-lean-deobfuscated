/- Reading edition
Shows that the cone built from a decreasing weight profile and nondegenerate digit data at
a prime lies in the fixed polar set.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2.RenamingEquivariance2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem cone_mem_fixedPolar (w : ZeroEstimates.Setup2) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) : InFixedPolar (w.cone2 P n a E) := by
  unfold Setup2.cone2
  split_ifs with h
  · have hN : InFixedPolar (layeredDigitSum (w.sys P h) n a E) := (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h) ha).outputNode E hE
    rw [fixed_polar_iff_fixed_proj_eq_zero] at hN ⊢
    rw [← ZeroEstimates.shiftIncrement_fixedProj, hN, Core.shift_increment_zero2]
  · intro q _
    simp

end ZeroEstimates.Field.Quantitative2.RenamingEquivariance2
