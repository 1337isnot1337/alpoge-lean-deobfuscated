/- Reading edition
Shows that the box sum of a decreasing profile construction and a nonnegative multiple
of its partition element belongs to the fixed polar. The hypotheses are standard window
conventions, decreasing profiles, and a uniform input. Names to read with care:
`coneSum2`, `IsSaturated2`, and `Scheme2` carry meaningless suffixes, and `hDataZ` is
the uniformity hypothesis.
-/

module

public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.PrimeCoordinates.M.MixedLiftSumsAndSubspacePairings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2.ProfileFixedPolar
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem profile_box_partition_in_fixed_polar (hW : ZeroEstimates.StandardWindowConventions) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroEstimates.IsDecreasingProfile n (a α))
    (t : ℝ≥0) {Z : SampleDomain → σ → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    InFixedPolar (ZeroEstimates.Cone.coneSum2 S n a Z ⊞₂ t • partitionValue W Z) := by
  have hx : InFixedPolar (ZeroEstimates.Cone.coneSum2 S n a Z) := (ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).2 Z hDataZ
  have hf : Invariant2 Z (ZeroEstimates.Cone.coneSum2 S n a Z) := ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S ha hDataZ
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul2, box_zero]
    exact hx
  · have hd := MixedLift.fixed_polar_compat_partitionElement (W := W) hDataZ ⟨hx.smul t⁻¹, (stabilizer_fixed_closed_subcone Z).1.smul t⁻¹ _ hf⟩
    have h := hd.box.smul t
    rwa [smul_box, smul_smul, mul_inv_cancel₀ ht, one_smul] at h

end ZetaTheory.IsSaturated2.ProfileFixedPolar
