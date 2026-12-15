/- Reading edition
Assuming band approximants exist, shows that for large constants and locally independent
data, the gram pairing between the reduced model point and the top element vanishes.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
import P.AuxiliaryBounds.B.BoxSumAndNondegeneratePairLemmas
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry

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

theorem exists_reduced_model_gram_top_eq_zero (hH : BandApproximantExists L) :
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
      pairing2 (w.restrictValue p (Λ.point2 X)) (expansion6.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 _ _ _ hFieldAux hFieldCondition _
  haveI : w.W.IsDense := Ext.isDense _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := EvalBounds.indep_of_nondegenerate_pair hG.nondegeneratePair
  have hfix : Invariant2 (fun o γ => X γ o) (Λ.point2 X) := by
    intro g' hg
    unfold Setup2.StructuralData.point2
    rw [smul_finset_box_sum]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((nondegenerate_family_iff.1 hG.hNondegenerate).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : pairing2 (Λ.point2 X) (expansion6.top w.W) = 0 := by
    rw [hFieldAux.top]
    exact (gram_partition_pair_of_indep hind hfix).2
  have hk : Filtration2.CancelsOnSteps (expansion6.top w.W) (expansion6.neg2 w.W) (Λ.point2 X) := SignedDigitExpansion.cancelsOnSteps_of_adapted (Invariant2.agreeOff hfix hFieldCondition)
  have hu : InAdaptedPathRange w.toLocalExpansionData (expansion6.top w.W) := by
    rw [hFieldAux.top]
    exact partition_element_output hFieldAux.compare_of_coordinate_dependence
  have hr : Filtration2.IsOpposite (w.restrictValue p (expansion6.top w.W)) (w.restrictValue p (expansion6.neg2 w.W)) := by
    simpa using reduce_smul_top_neg_opposite w.toLocalExpansionData p expansion6 1
  have hExpansionProperty := (reduce_preserves_cancel_gram_box w.toLocalExpansionData p hu (block_neg_output expansion6) (SignedDigitExpansion.of_equiv2 expansion6) (SignedDigitExpansion.of_equiv2 expansion6) hk hr).2.1
  rw [← reduce_top w.toLocalExpansionData p expansion6, hExpansionProperty, h0]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
