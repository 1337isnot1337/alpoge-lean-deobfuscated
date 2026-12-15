/- Reading edition
Shows that when p ≥ 3, a box sum of weighted support terms indexed by a nondegenerate
family of modular coordinates has Gaussian moments, given admissible profile weights.
-/

module

public import P.PrimeCoordinates.L.LogarithmicMeasureCharacterizationPart2
import P.PrimeCoordinates.W.WeightedSupportSumMomentBoundsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

theorem WeightedSupportSystem.gaussian_moments_and_box (D : WeightedSupportSystem W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, isAdmissibleWeight p (γ α)) :
    HasGaussianMoments (coneSum Finset.univ fun α => D.digitPartition (γ α) (E α)) :=
  D.support_sum_has_gaussian_moments hγ hE hp
end AuxiliaryTheory.PrimeCoordinates
