/- Reading edition
Defines an explicit prime threshold and two conditional statements concerning large Galois
images for non-CM curves and a relation between pairs of curves.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

noncomputable def largePrimeThreshold3 (c γ d : ℕ) (κ a : ℝ) : ℝ :=
  (10 ^ 50 * (c + 1) * (d * (γ + 1) * (1 + a) / (1 - 5 * κ / 6)) ^ 2) ^ (8 * (γ + 1))

def LargePrimeGaloisImageBound (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → HeightRadicalBound2 F κ a →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → NoComplexMultiplication W → p.Prime →
      largePrimeThreshold3 c γ (finrank ℚ F) κ a < p → GaloisImageContainsSL W p

def LargePrimeCurvePairImplication (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → HeightRadicalBound2 F κ a →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      largePrimeThreshold3 c γ (finrank ℚ F) κ a < p → HasCompatibleTorsionBases W₁ W₂ p → HasGaloisEquivariantIsogeny W₁ W₂

end ArithmeticResults
