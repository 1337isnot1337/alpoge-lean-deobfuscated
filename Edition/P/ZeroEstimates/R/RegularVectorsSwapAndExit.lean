/- Reading edition
Derives both a profile-averaging swap property and a modular exit property for pairs of
integer-valued maps satisfying a growth-scale prime weighting, regularity assumptions, and
logarithmic level bounds.
-/

module
public import P.ZeroEstimates.B.BranchConfigurationsAndEnergyInputs
import P.ZeroEstimates.T.TwoCoordinateModularTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem pair_bound_of_size_and_prime_bounds (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {V : Fin 2 → SampleDomain → ℤ}
    {q multiplier3 : ℕ} [NeZero q] (hR : shearCompatiblePair ω S n V q multiplier3) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    midpointAveragingStep w ω S G n V := by
  exact NumberFieldResults.midpointAveraging_of_shearPair w hreg hR hn

theorem modulus_bound_of_size_and_prime_bounds (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {V : Fin 2 → SampleDomain → ℤ}
    {q multiplier3 : ℕ} [NeZero q] (hR : shearCompatiblePair ω S n V q multiplier3) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    pairToSingleModulus w ω S G n V q := by
  exact NumberFieldResults.pairToSingleModulus_of_shear w hreg hR hn

end ZeroEstimates
