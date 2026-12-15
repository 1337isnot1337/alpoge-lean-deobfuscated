/- Reading edition
Shows a box sum of weighted support elements from a nondegenerate family with admissible
weights satisfies a target predicate when p ≥ 3.
-/

module

public import P.AuxiliaryBounds.L.LogarithmicMeasureUniqueness
import P.AuxiliaryBounds.W.WeightedSupportSumGaussianMoments

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

theorem WeightedSupportData.has_gaussian_moments_of_nondegenerate (D : WeightedSupportData W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, isAdmissibleWeight p (γ α)) :
    HasGaussianMoments (coneSum Finset.univ fun α => D.digitCone (γ α) (E α)) :=
  D.has_gaussian_moments_weighted_support_sum hγ hE hp
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
