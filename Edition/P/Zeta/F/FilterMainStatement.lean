/- Reading edition
Defines `FilterStatement` and proves nothing. It states that some natural
constants `C` and `c` work for every setup, scaling, and grid point satisfying
the scale, size, and admissibility hypotheses, and for the stated ranges of
`ε`, `Θ`, `r`, and `κ`. The conclusion gives a nonempty index set with an
injective grid lift and a coordinate bound. For each stated radius it gives a
controlled approximation of the simplex family by a reweighted truncated family.
Under the further modulus, vanishing weight, and cell approximation hypotheses,
it gives the `Le` bound with error `C * r ^ 2 * √(ε * κ)`.
Names left unchanged: `simplexFamily` and `truncatedSimplexFamily` are imported
names, and this file states no simplex condition for them.
-/

module

public import P.Zeta.F.FilterGridLiftsAndWindowWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

def FilterStatement : Prop :=
  ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ), kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → logTwoSteps = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (CoordIndex2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (gridLiftInt 𝓔 N) ∧
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        TransferCertificate.ControlledApprox (simplexFamily (w := w) 𝓔 N ϖ R) (TransferCertificate.reweight (5 * m : ℝ≥0) id (truncatedSimplexFamily 𝓔 N ϖ R))
            (PrimePowerApproximation.lowDigitSum sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : CoordIndex2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q (windowIndicatorSum g i₀ kl logTwoSteps α))) →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
            Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
              (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) (C * r ^ 2 * √(ε * κ))

end ZetaTheory.Filter
