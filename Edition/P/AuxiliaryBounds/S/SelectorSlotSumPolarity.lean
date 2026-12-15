/- Reading edition
Shows that the selector slot sum built from vanishing-weight families is in the fixed
polar for every nondegenerate input when the constants are large enough.
-/

module
public import P.AuxiliaryBounds.G.GaloisMomentCombinedPointFamilies
public import P.AuxiliaryBounds.S.SelectorSlotCombinedGoodPoints
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.SlotExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem selectorSlotSum_inFixedPolar {sc : InfiniteDepthScaling} {ν : Type} {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (stepSet2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ stepSet2, a i = 0)
    (J : ∀ i : stepSet2, w.VanishingWeights sc i.1.2 (AlgNumbers i.1.1) (a i.1)) (hc : w.supportedSet ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : SampleDomain → ResidueVector w.D (AlgNumbers γ)} (hX : Uniform2 X) :
    InFixedPolar (w.selectorSlotSum stepSet2 J γ X) := by
  have hC := w.toLocalExpansionData.toExt.polar_weighted_box
  have h0 : InFixedPolar (0 : w.W.M.F) := fun p _ => by simp
  have key : ∀ l : List w.W.M.F, (∀ x ∈ l, InFixedPolar x) → InFixedPolar (l.foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons y l ih =>
      intro hl
      simp only [List.foldr_cons]
      exact hC.2.1 _ _ (hl y List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  unfold Setup2.selectorSlotSum coneSum
  refine key _ fun x hx => ?_
  obtain ⟨τ', -, rfl⟩ := List.mem_map.1 hx
  split
  next h => exact (J ⟨(γ, τ'), h⟩).outputNode X hX
  next => exact h0

end ZeroEstimates.Field.Quantitative2.SlotExtension
