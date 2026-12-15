/- Reading edition
Given rational points near two summands whose sum lies in the fixed polar set, produces a
rational point of controlled height that is nearly fixed under projection and close to the
sum.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.R.RationalProjectionNearPolarSum

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

theorem exists_rat_approx_of_polar_sum (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {y z y1 zPrime2 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : InFixedPolar (y1 ⊞₂ zPrime2))
    (hd₁ : dist y y1 ≤ ε₁) (hd₂ : dist z zPrime2 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.supportedSet * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.supportedSet * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      norm2 (fixedProj u) ≤ δ ∧ dist u (y1 ⊞₂ zPrime2) ≤ 4 * (w.supportedSet + 1) * (ε₁ + ε₂ + 5 * δ) := by
  exact exists_rat_projection_near_polar_sum w hy hz hR₁ hR₂ hN hd₁ hd₂ hδ hδ1

end OutputSplit

end ZetaTheory
