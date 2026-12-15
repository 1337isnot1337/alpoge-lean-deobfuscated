/- Reading edition
Combines box estimates and grid bounds to derive a height inequality involving successive
filtration sums and local contributions from two disjoint sets of primes.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

open Classical in
theorem chain_of_normal {supportedSet : ℝ} {m0 : ℕ} (hL : BoxEstimates h supportedSet m0) (ν : h.LocalPointData) {P₁ P₂ : Finset (Place2 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {basePoint6 y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (hDeltaLeR3 : δ ≤ R₁) (hBasicCell : h.isFiniteBasic basePoint6) (compatibility_of_successive_data : h.isFiniteBasic y₁) (hBasicF : h.isFiniteBasic f₁) (hSumBasic : h.isFiniteBasic (basePoint6 ⊞₂ y₁))
    (hGridBounded5 : GridBounded basePoint6 δ R₁) (my : GridBounded y₁ δ R₁) (estimates_of_tangent_lift : GridBounded f₁ δ R₁) (mp : GridBounded (basePoint6 ⊞₂ y₁) δ R₁)
    (hE : h.negativeDegreeIntegral basePoint6 - m ≤ h.negativeDegreeIntegral ((basePoint6 ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (supportedSet * R₁ * Real.log (2 * R₁ / δ)) - weightedSum8 ν basePoint6 + h.adjustedD ν y₁ +
      ∑ p ∈ P₁, h.logPrimeWeight p * (h.stageFactor p).b (basePoint6 ⊞₂ y₁) (ν.n p) +
      (h.negativeDegreeIntegral f₁ - ∑ p ∈ P₂, h.logPrimeWeight p * (h.stageFactor p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.logPrimeWeight p * (h.stageFactor p).b ((basePoint6 ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box basePoint6 y₁ δ R₁ hδ hDeltaLeR3 hBasicCell compatibility_of_successive_data hGridBounded5 my ν ∅ (by simp)
  have h2 := hL.box (basePoint6 ⊞₂ y₁) f₁ δ R₁ hδ hDeltaLeR3 hSumBasic hBasicF mp estimates_of_tangent_lift
    (⟨P₂, ν.n, ν.volume3⟩ : h.LocalPointData) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [LocalExpansionData.adjustedD, weightedSum8, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end ZeroEstimates.Field.Quantitative2.admissibleDefect
