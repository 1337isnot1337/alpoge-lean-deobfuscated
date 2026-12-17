/- Reading edition
This module restates two imported bounds and proves nothing new.
`shiftModVector_le_at_node` is `NodeTranslation.node_translation_bound`. Under
`ScaleBounds7` and moduli and size hypotheses, it bounds a `shiftModVector` term by
`PrimePowerApproximation.lowDigitSum sc 5` for `v` equal to `some (-1)`, `some (-2)`,
or `none`. `residualShiftAct_le` is `SmallModulusShift.digitShift_le_of_small_modulus`.
Under `TranscendenceBasisAlgSize` and size hypotheses including
`(N₁ : ℝ) * sc.T ^ 10 ≤ N`, it bounds a `residualShiftAct` term by
`PrimePowerApproximation.lowDigitSum sc 6`.
Warnings: `truncatedSimplexFamily` states no simplex condition.
`shiftModVector_le_at_node` names no node in its statement.
`PrimePowerApproximation.lowDigitSum` is a power of `sc.T`, not a digit sum.
`TranscendenceBasisAlgSize` is a bundle of size bounds, with no transcendence basis.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.R.ResidueBoxTranslationsAndNodeBounds
public import P.Zeta.S.SmallSecondModulusShift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem shiftModVector_le_at_node : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (radius : ℝ),
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius) →
      (κ : ℝ) * (m + 1) * (1 + Real.log radius) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * radius * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.VanishingWeights sc (Q i) (Cone.prefixProfile n' (𝒥.indicator 1))) (v : IntegralProjectivePoint),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (shiftModVector (𝓔 := 𝓔) (N := N) b) (placeModFamily (κ := κ) J v) (filterFamily m v (gridLiftInt 𝓔 N)) (PrimePowerApproximation.lowDigitSum sc 5) := by
  exact NodeTranslation.node_translation_bound

theorem residualShiftAct_le : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl extraSteps : ℕ),
      TranscendenceBasisAlgSize C c sc g ε Θ r κ m N ϖ i₀ kl extraSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius) → Real.log radius ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (StructuralData.scaledPartitionFamily (5 * m : ℝ≥0))
        (PrimePowerApproximation.lowDigitSum sc 6) := by
  exact SmallModulusShift.digitShift_le_of_small_modulus

end ZetaTheory.Filter
