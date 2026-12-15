/- Reading edition
Formulates existence of a measurable profile bounded by one and equal to one on [ℓ/2, 2ℓ],
with a depth one approximation error of 200/S.
-/

module
public import P.ZeroEstimates.V.VanishingLiftScaleWitnesses
public import P.ZeroEstimates.Q.QuantitativeApproximationPredicates
public import P.ZeroEstimates.R.ResidueApproximationDefinitions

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
