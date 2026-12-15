/- Reading edition
Defines a proposition asserting a uniform exponent c such that, under polynomial growth
conditions on the scale parameters, a positive path parameter estimate and an accompanying
lattice condition hold.
-/

module
public import P.ZeroEstimates.W.WindowWeightsAndTwoSlotForms
public import P.ZeroEstimates.B.BranchConfigurationsAndEnergyInputs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def positivePathHypothesis : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G : ℝ), GrowthScale ω S G →
    ∀ (t : ℝ) (k Y B i₀ n N' : ℕ) [NeZero (Y * N')],
      S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → ω.InDyadicRange Y (S ^ c)⁻¹ →
      2 ≤ B → (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) → Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 →
      HasMeanWeightTransformBound w ω S n (integerDigitPair Y N') (signedRampDifference t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8)
          (2 * Y) t ((k : ℝ) * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) ∧
        shearCompatiblePair ω S n (integerDigitPair Y N') (Y * N') Y

end ZeroEstimates
