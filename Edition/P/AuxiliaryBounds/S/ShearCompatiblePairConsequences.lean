/- Reading edition
Derives two consequences of shear compatibility under growth scale assumptions and a
uniform bound on the depth times each supported prime’s logarithm.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
import P.AuxiliaryBounds.F.FieldBoundsRenamingInvariance
import P.AuxiliaryBounds.S.ShearPairToSingleModulus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap_of_regular_vectors (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {V : Fin 2 → SampleDomain → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.shearCompatiblePair ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.midpointAveragingStep ω S G n V := by
  exact TwoProfileCone.midpointAveraging_of_shearPair w hreg hR hn

theorem exit_of_regular_vectors (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {V : Fin 2 → SampleDomain → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.shearCompatiblePair ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.pairToSingleModulus ω S G n V β q := by
  exact TwoProfileCone.pairToSingleModulus_of_shear w hreg hR hn

end ZeroEstimates.Field.Quantitative2
