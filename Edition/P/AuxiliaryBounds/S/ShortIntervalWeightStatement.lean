/- Reading edition
Defines a proposition asserting that, under explicit parameter constraints, a measurable
cutoff equal to one near l exists with a quantified weighted equidistribution property.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def DepthOnePlateauApproximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l : ℝ) (Y q : ℕ) [NeZero q],
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 2 ≤ xVal2 → Real.log S ≤ xVal2 → Real.log G ≤ xVal2 →
    ω.SupportedIn (l ^ c) (Real.exp xVal2) → w.HasVanishingLift ω Y (S ^ c)⁻¹ → 100 * xVal2 ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G →
    l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y → w.SizeParams ω S 1 (fun _ : Unit => q) → Real.log q ≤ xVal2 →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile U) β (fun _ => q) (l * xVal2 ^ c) (200 / S)

end ZeroEstimates.Field.Quantitative2
