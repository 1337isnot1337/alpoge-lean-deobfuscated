/- Reading edition
Shows that for a good configuration with independence hypotheses and weights t bounded by
one, the gram pairing of the top residue element with the associated weighted combination
is nonnegative.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.TopDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_top_weighted_combination_nonneg {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {k : RenamingGroup} {blockX blockW : SignedDigitExpansion}
    (hk : ∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) (hRenameW2 : ∀ α, rename2 k (W α) = W α)
    (hBX : blockX.Is (fun o α => X (pos α) o)) (hBlockW2 : blockW.Is (fun o α => W α o))
    (hLocalW : blockW.isLocalOffBlock (fun o γ => X γ o))
    (hLocalX2 : blockX.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ pairing2 (blockW.top (w.A.res p.1.P)) (reducedResidueMixture w p X pos t) := by
  have hIndepXW : Indep (fun o γ => X γ o) (fun o α => W α o) := (nondegenerate_pair_iff.1 hG.nondegeneratePair).2.2
  have hGramScaledZero : ∀ α, pairing2 (blockW.top (w.A.res p.1.P)) (t α • partitionValue (w.A.res p.1.P) (residueLiftMap p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α => W α o) (residueLiftMap p (X (pos α))) := by
      refine hIndepXW.symm.mono (fun _ _ h => h) ?_
      intro o o' h
      have h1 : X (pos α) o = X (pos α) o' := congrFun h (pos α)
      simp only [residueLiftMap, Setup2.galoisIntegerLift, h1]
    rw [hBlockW2.top, inner_smul_right2, (partitionElement_pair_of_indep hI).2, mul_zero]
  have hsum := sum_inner_le_inner_finset_box_sum (blockW.top (w.A.res p.1.P)) Finset.univ
    (fun α => t α • partitionValue (w.A.res p.1.P) (residueLiftMap p (X (pos α))))
  simp only [hGramScaledZero, Finset.sum_const_zero] at hsum
  simpa [reducedResidueMixture, mixRows] using hsum

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.TopDecomposition
