/- Reading edition
Bounds squared distance between a profile sum and an equivariant map using their partition
Gram difference, two approximate order bounds, and a small fixed projection.
-/

module

public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
import P.Auxiliary.O.OrthogonalCoreCompatibleFamily
import P.Zeta.W.WittDualityGramDeficitBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_sq_le_partition_gram_gap (hW : ZeroEstimates.StandardWindowConventions) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, ZeroEstimates.IsDecreasingProfile n (b α))
    {K : ℝ≥0} (hBoundK3 : ∀ α i, ∀ μ ∈ admissibleWindow p, b α i μ ≤ K) {h : (SampleDomain → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : ApproxLe δ (ZeroEstimates.Cone.coneSum2 S n b) h) (hl₂ : ApproxLe δ h fun E => K • partitionValue W E)
    (h₀ : ∀ E : SampleDomain → σ → ZMod (p ^ n), Uniform2 E → norm2 (fixedProj (h E)) ≤ δ)
    {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) :
    dist (ZeroEstimates.Cone.coneSum2 S n b E) (h E) ^ 2 ≤
      K * (pairing2 (h E) (partitionValue W E) - pairing2 (ZeroEstimates.Cone.coneSum2 S n b E) (partitionValue W E)) +
        10 * δ * (K * norm2 (partitionValue W E) + norm2 (h E) + norm2 (ZeroEstimates.Cone.coneSum2 S n b E) + δ) := by
  have hfix : Invariant2 E (h E) := fun g hg => by rw [hh g E hE, hg]
  have hNormQuadLe : norm2 (ZeroEstimates.Cone.coneSum2 S n b E) ^ 2 - δ * norm2 (ZeroEstimates.Cone.coneSum2 S n b E) ≤
      pairing2 (ZeroEstimates.Cone.coneSum2 S n b E) (h E) :=
    gram_lower_of_approx_shift (ZeroEstimates.Cone.cone_sum_equivariant_polar S hb) (ZeroEstimates.Cone.cone_sum_le_scaled_partition S hb fun α μ hμ => hBoundK3 α 0 μ hμ) hE.1
      (f := id) hE hfix ((approx_le_iff_shift_invariant.mp hl₁) E hE)
  have hUp := UpperStep.gram_deficit_le_partition_gram_gap S hW hb hBoundK3 hh hδ hl₁ hl₂ h₀ hE
  have h1 := normOf_nonneg (ZeroEstimates.Cone.coneSum2 S n b E)
  have h2 := normOf_nonneg (h E)
  have h3 := normOf_nonneg (partitionValue W E)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner]
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ZetaTheory.IsSaturated2
