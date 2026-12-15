/- Reading edition
Defines the hypothesis that, for some exponent c, every vanishing-lift setup with suitably
large parameters admits a shear-compatible pair satisfying positive path estimates for all
signed ramp differences in range.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def positivePathHypothesis (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (ω : PrimeWeights2) (S G : ℝ), w.GrowthScale ω S G →
    ∀ (Y n N' : ℕ) [NeZero (Y * N')], w.HasVanishingLift ω Y (S ^ c)⁻¹ →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 → S ^ c ≤ (Y : ℝ) →
      ∃ V : Fin 2 → SampleDomain → 𝓞 L, w.shearCompatiblePair ω S n V β (Y * N') ∧
        ∀ (t : ℝ) (k B i₀ : ℕ), S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → 2 ≤ B →
          (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
          w.HasMeanWeightTransformBound ω S n V (signedRampDifference t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8) (Y ^ 2) t
            ((k : ℝ) * t)
            (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2))

end ZeroEstimates.Field.Quantitative2
