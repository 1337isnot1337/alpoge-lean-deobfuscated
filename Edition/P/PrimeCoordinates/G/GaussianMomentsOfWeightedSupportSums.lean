/- Reading edition
Under W.IsDense and prime p ≥ 3, proves HasGaussianEvenMomentBounds for a finite coneSum
of weighted supports with isAdmissibleWeight p weights on Uniform2 coordinates E.
-/

module

public import P.PrimeCoordinates.S.ScalingInvariantDigitMeasure
import P.PrimeCoordinates.W.WeightedSupportMomentRecursion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

theorem WeightedSupportSystem.hasGaussianMoments_coneSum (D : WeightedSupportSystem W) (hp : 3 ≤ p) {σ : Type}
    [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, isAdmissibleWeight p (γ α)) :
    HasGaussianEvenMomentBounds (coneSum Finset.univ fun α => D.weightedSupport (γ α) (E α)) :=
        D.support_sum_has_gaussian_moments hγ hE hp

end AuxiliaryTheory.PrimeCoordinates
