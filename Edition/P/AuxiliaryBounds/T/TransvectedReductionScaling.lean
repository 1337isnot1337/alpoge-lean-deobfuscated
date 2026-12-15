/- Reading edition
Assuming band approximants exist, shows a scalar multiple of the reduced model equals the
reduced model of the transvected family under the stated locality hypotheses.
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
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_reduction_eq_transvected (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    ∀ (k : RenamingGroup) (expansion3 expansion6 : SignedDigitExpansion), (∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) → (∀ α, rename2 k (W α) = W α) →
      expansion3.Is (fun o α => X (pos α) o) → expansion6.Is (fun o α => W α o) → expansion6.isLocalOffBlock (fun o γ => X γ o) →
      expansion3.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      k • w.restrictValue p (Λ.point2 X) = w.restrictValue p (Λ.point2 (transvectSelectedRows w X pos W)) := by
  classical
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 hBoxAux hBoxSpec _ _ _ _
  have hXNondeg : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.mp hG.hNondegenerate).1
  have hSmulModelEq : k • Λ.point2 X = Λ.point2 (transvectSelectedRows w X pos W) := by
    simp only [Setup2.StructuralData.point2, smul_finset_box_sum]
    congr 1
    funext γ
    rw [Λ.eqv γ k (X γ) (hXNondeg γ), hBoxAux γ]
  rw [← hSmulModelEq, EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, LocalExpansionData.reduce_action]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
