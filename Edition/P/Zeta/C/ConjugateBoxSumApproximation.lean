/- Reading edition
Defines the property that every nondegenerate family of inputs yields a conjugate box sum
admitting a path approximation with error ε scaled by the square root of the index count.
-/

module

public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroEstimates.Field.Quantitative2.Setup2 L)

def conjugateBoxSumApprox {σ : Type} [Fintype σ] [DecidableEq σ] {sc : InfiniteDepthScaling} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, SampleDomain → ResidueVector w.D (q α), Uniform2 (fun o α => X α o) →
    w.PathApproximation (w.combinedConjugateBoxSum J X) R D (ε * Real.sqrt (Fintype.card σ))

end ZetaTheory
