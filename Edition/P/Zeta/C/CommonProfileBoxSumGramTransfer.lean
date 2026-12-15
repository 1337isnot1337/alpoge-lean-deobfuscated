/- Reading edition
Shows that adjoining a gathered box sum with a common profile to the first argument
decreases the transformed Gram pairing by at most Z⁻ᵏ.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.G.GramComparisonByAddingGatheredSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

theorem gram_le_of_adjoin_common_profile : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (haData hQuotSize2 hsData : ι → ℕ)
      [∀ i, NeZero (haData i)] [∀ i, NeZero (hQuotSize2 i)] [∀ i, NeZero (hsData i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (haData i))
      (W : ∀ i, SampleDomain → ResidueVector E.w.D (hQuotSize2 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (hsData i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m (a i) (haData i)) →
      (∀ i, E.SizeParams m (c i) (hQuotSize2 i)) → (∀ i, E.SizeParams m s (hsData i)) → E.liftStable m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) → (∀ i, E.AdmissibleModulus m r (hsData i)) → (∀ i, E.AdmissibleModulus m r (hQuotSize2 i)) →
      E.jointlyNondegenerate X → E.jointlyNondegenerate W → E.jointlyNondegenerate D → Uniform2 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      AuxiliaryTheory.PrimeCoordinates.Indep (fun ω => ((fun i => X i ω), (fun i => W i ω))) (fun ω i => D i ω) →
      pairing2 (E.S.reduce2 (E.combinedOutput a haData X)) (E.S.reduce2 (E.combinedOutput c hQuotSize2 W)) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput a haData X ⊞₂ E.combinedOutput (fun _ => s) hsData D)) (E.S.reduce2 (E.combinedOutput c hQuotSize2 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₀, h⟩ := GatheredGramBounds.gram_le_after_box_add_common_sum (L := L) κ k
  refine ⟨k', c₀, ?_⟩
  intro E hE ι _ _ m r a c s haData hQuotSize2 hsData _ _ _ X W D hcard hr hFa hFc hFs hRs _ hRCondition _ hX hW hD hXD _
  exact h E hE m r a c s haData hQuotSize2 hsData X W D hcard hr hFa hFc hFs hRs hRCondition hX hW hD hXD

end Moduli

end ZetaTheory.ZeroDensityData2

end
