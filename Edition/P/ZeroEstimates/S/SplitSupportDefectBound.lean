/- Reading edition
Bounds height and weighted local pairings across a disjoint two-part support split for
iterated box sums of finite-basic grid-bounded filtrations under quantitative box
estimates.
-/

module
public import P.ZeroEstimates.L.LocalWeightedSupportSum
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.ZeroEstimates.B.BoxEstimateHypotheses
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2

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
    (hE : h.integratedScore basePoint6 - m ≤ h.integratedScore ((basePoint6 ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (supportedSet * R₁ * Real.log (2 * R₁ / δ)) - weightedSum7 ν basePoint6 + h.adjustedD ν y₁ +
      ∑ p ∈ P₁, h.logPrimeWeight p * (h.stageFactor p).b (basePoint6 ⊞₂ y₁) (ν.n p) +
      (h.integratedScore f₁ - ∑ p ∈ P₂, h.logPrimeWeight p * (h.stageFactor p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.logPrimeWeight p * (h.stageFactor p).b ((basePoint6 ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box basePoint6 y₁ δ R₁ hδ hDeltaLeR3 hBasicCell compatibility_of_successive_data hGridBounded5 my ν ∅ (by simp)
  have h2 := hL.box (basePoint6 ⊞₂ y₁) f₁ δ R₁ hδ hDeltaLeR3 hSumBasic hBasicF mp estimates_of_tangent_lift
    (⟨P₂, ν.n, ν.volume3⟩ : h.LocalPointData) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [LocalExpansionData.adjustedD, weightedSum7, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end ZeroEstimates.Field.Quantitative2.admissibleDefect
