/- Reading edition
Shows that for a good configuration, adding the top element absorbs the original lifts, so
mixing the sums of lifts plus top equals mixing only the added lifts plus top.
-/

module

public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.M.MixedRowsResidueReduction
public import P.AuxiliaryBounds.P.PartitionInvarianceAndRowMixing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mixRows_add_top_eq {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {blockX : SignedDigitExpansion} (hBX : blockX.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    mixRows (w.A.res p.1.P) (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) t ⊞₂ blockX.top (w.A.res p.1.P) =
      mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (W α)) t ⊞₂ blockX.top (w.A.res p.1.P) := by
  rw [← ReductionOfMixedRows.reduce_mix_rows_add_top hG hBX t _ (Or.inl rfl),
    ← ReductionOfMixedRows.reduce_mix_rows_add_top hG hBX t _ (Or.inr rfl), ReductionOfMixedRows.mixRows_add_residueLift_top hG hBX t ht]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
