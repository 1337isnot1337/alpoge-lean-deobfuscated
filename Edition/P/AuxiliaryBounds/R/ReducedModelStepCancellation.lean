/- Reading edition
Shows step cancellation is preserved under finite box sums, and then that for large
constants the reduced model point cancels on steps between the top element and its
negation, given local independence hypotheses.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.Filtrations.O.OppositePairBoxCompatibility
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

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

theorem cancelsOnSteps_finsetBoxSum2 {K : Type} [Field K] {W : EquivariantModel K} {Ξ targetElement : W.M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) : Filtration2.CancelsOnSteps Ξ targetElement (coneSum s u) := by
  apply Filtration2.IsOpposite.cancels_of_le_either hOpposite6
  have h₁ := sum_inner_le_inner_finset_box_sum Ξ s u
  have h₂ := sum_inner_le_inner_finset_box_sum targetElement s u
  have h₀ : ∑ i ∈ s, (pairing2 Ξ (u i) + pairing2 targetElement (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_comm Ξ, inner_comm targetElement]; exact Filtration2.IsOpposite.admissible_of_choice hOpposite6 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [inner_comm (coneSum s u) Ξ, inner_comm (coneSum s u) targetElement]
  linarith

theorem exists_reduced_model_cancelsOnSteps (hH : BandApproximantExists L) :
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
      Filtration2.CancelsOnSteps (expansion6.top (w.A.res p.1.P)) (expansion6.neg2 (w.A.res p.1.P)) (w.restrictValue p (Λ.point2 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 _ _ _ hFieldAux hFieldCondition _
  haveI : w.W.IsDense := w.toLocalExpansionData.isDense
  have hTopNegCompat : Filtration2.IsOpposite (expansion6.top w.W) (expansion6.neg2 w.W) := top_neg_isOpposite w.toLocalExpansionData expansion6
  have hXNondeg : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.mp hG.hNondegenerate).1
  have hPartsTopNeg : ∀ γ ∈ (Finset.univ : Finset ν),
      Filtration2.CancelsOnSteps (expansion6.top w.W) (expansion6.neg2 w.W) (Λ.part γ (X γ)) := by
    intro γ _
    have hCoordOfFamilyEq : determinedBy (X γ) (fun o γ' => X γ' o) := fun o o' h => congrFun h γ
    have hfix : Invariant2 (fun o γ' => X γ' o) (Λ.part γ (X γ)) := Invariant2.mono (Λ.fix γ (X γ) (hXNondeg γ)) hCoordOfFamilyEq
    exact (orthogonality_of_coordinate_separation2 w.toLocalExpansionData expansion6 (Λ.outputNode γ (X γ) (hXNondeg γ)) (Invariant2.agreeOff hfix hFieldCondition)).1
  have hy : Filtration2.CancelsOnSteps (expansion6.top w.W) (expansion6.neg2 w.W) (Λ.point2 X) := cancelsOnSteps_finsetBoxSum2 hTopNegCompat Finset.univ hPartsTopNeg
  have htop : expansion6.top w.W = partitionValue w.W (fun o α => W α o) := by
    have hB' : Setoid.ker (fun o α => W α o) = expansion6.coord3 := hFieldAux
    unfold partitionValue SignedDigitExpansion.top
    rw [hB']
  have hu : InAdaptedPathRange w.toLocalExpansionData (expansion6.top w.W) := by
    rw [htop]
    exact partition_element_output hFieldAux.compare_of_coordinate_dependence
  have hu' : InAdaptedPathRange w.toLocalExpansionData (expansion6.neg2 w.W) := block_neg_output expansion6
  have hr : Filtration2.IsOpposite (w.restrictValue p (expansion6.top w.W)) (w.restrictValue p (expansion6.neg2 w.W)) := by
    simpa only [one_smul] using reduce_smul_top_neg_opposite w.toLocalExpansionData p expansion6 1
  have hk := (reduce_preserves_cancel_gram_box w.toLocalExpansionData p hu hu' hTopNegCompat hTopNegCompat hy hr).1
  rwa [reduce_top w.toLocalExpansionData p expansion6, reduce_neg4 w.toLocalExpansionData p expansion6] at hk

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
