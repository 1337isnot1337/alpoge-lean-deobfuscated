/- Reading edition
Constructs a rational approximation to the box sum of two rational elements with explicit
radius and logarithmic height bounds that preserves prime-reduction box sums and
lower-bounds global distance at most good primes.
-/

module
public import P.ZeroEstimates.Q.QuantitativeLimitData
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction
public import P.ZeroEstimates.R.RationalBoxSumReductionApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_rat_box_sum_approx (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.supportedSet ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.supportedSet * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.ForMostGoodPrimes δ fun P => dist (w.reduce2 P v) (w.reduce2 P y ⊞₂ w.reduce2 P z) ≤ δ ∧
        dist y z ≤ dist (w.reduce2 P y) (w.reduce2 P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := exists_rat_box_approx_and_dist_le w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end ZeroEstimates.Field.Quantitative2
