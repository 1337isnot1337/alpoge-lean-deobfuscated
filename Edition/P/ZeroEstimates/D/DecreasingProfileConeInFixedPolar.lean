/- Reading edition
Shows that the cone associated with a decreasing profile and a nondegenerate prime-power
residue variable belongs to the fixed polar.
-/

module
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.C.CorePushforwardCompatibility

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2.NondegLift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem cone_mem_fixedPolar (w : ZeroEstimates.Setup2) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) : InFixedPolar (w.cone2 P n a E) := by
  unfold Setup2.cone2
  split_ifs with h
  · have hN : InFixedPolar (layeredDigitSum (w.sys P h) n a E) := (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h) ha).outputNode E hE
    rw [fixed_polar_iff_fixed_proj_eq_zero] at hN ⊢
    rw [← ZeroEstimates.shiftIncrement_fixedProj, hN, Core.pushforward_zero]
  · intro q _
    simp

end ZeroEstimates.Field.Quantitative2.NondegLift
