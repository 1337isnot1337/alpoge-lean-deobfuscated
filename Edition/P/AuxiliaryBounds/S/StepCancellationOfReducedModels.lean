/- Reading edition
Shows that step cancellation for an opposite pair is preserved by finite sums, and that,
assuming band approximants exist, reduced transvected models cancel on the residue steps.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Filtrations.O.OppositePairBoxCompatibility
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData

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

theorem cancels_on_steps_finset_sum {K : Type} [Field K] {W : EquivariantModel K} {Ξ targetElement : W.M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) : Filtration2.CancelsOnSteps Ξ targetElement (coneSum s u) := by
  apply Filtration2.IsOpposite.cancels_of_le_either hOpposite6
  have h₁ := sum_inner_le_inner_finset_box_sum Ξ s u
  have h₂ := sum_inner_le_inner_finset_box_sum targetElement s u
  have h₀ : ∑ i ∈ s, (pairing2 Ξ (u i) + pairing2 targetElement (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_comm Ξ, inner_comm targetElement]; exact Filtration2.IsOpposite.admissible_of_choice hOpposite6 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [inner_comm (coneSum s u) Ξ, inner_comm (coneSum s u) targetElement]
  linarith

theorem reduced_model_cancels_on_steps (hH : BandApproximantExists L) :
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
      Filtration2.CancelsOnSteps (expansion3.top (w.A.res p.1.P)) (expansion3.neg2 (w.A.res p.1.P)) (w.restrictValue p (Λ.point2 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 _ _ hBX _ _ hFinalInput
  haveI : w.W.IsDense := w.isDense
  have hU : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 hG.hNondegenerate).1
  have hTopNegOpposite : Filtration2.IsOpposite (expansion3.top w.W) (expansion3.neg2 w.W) := top_neg_isOpposite w.toLocalExpansionData expansion3
  have hPartsCancel : ∀ γ, Filtration2.CancelsOnSteps (expansion3.top w.W) (expansion3.neg2 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      have hfix : PrimeCoordinates.Invariant2 (fun o α' => X (pos α') o) (Λ.part (pos α) (X (pos α))) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h α
      exact cancelsOnSteps_of_on2 w.toLocalExpansionData expansion3 (DigitPartitions.on_of_fixed hBX hfix)
    · have hfix : PrimeCoordinates.Invariant2 (fun o => ((fun γ' : {γ // γ ∉ Set.range pos} => X γ'.1 o), fun α => W α o))
          (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun (congrArg Prod.fst h) ⟨γ, hγ⟩
      exact (orthogonality_of_coordinate_separation2 w.toLocalExpansionData expansion3 (Λ.outputNode _ _ (hU _)) (hfix.agreeOff hFinalInput)).1
  have hCombinedCancels : Filtration2.CancelsOnSteps (expansion3.top w.W) (expansion3.neg2 w.W) (Λ.point2 X) :=
    cancels_on_steps_finset_sum hTopNegOpposite _ fun γ _ => hPartsCancel γ
  have htop : partitionValue w.W (fun o α => X (pos α) o) = expansion3.top w.W := by
    simp only [partitionValue, SignedDigitExpansion.top]
    rw [show Setoid.ker (fun o α => X (pos α) o) = expansion3.coord3 from hBX]
  have hpu : InAdaptedPathRange w.toLocalExpansionData (expansion3.top w.W) := htop ▸ partition_element_output (h := w.toLocalExpansionData) (SignedDigitExpansion.Is.compare_of_coordinate_dependence hBX)
  have hr := reduce_smul_top_neg_opposite w.toLocalExpansionData p expansion3 1
  simp only [one_smul] at hr
  have hk := (reduce_preserves_cancel_gram_box w.toLocalExpansionData p hpu (block_neg_output expansion3) hTopNegOpposite hTopNegOpposite hCombinedCancels hr).1
  rwa [reduce_top, reduce_neg4] at hk

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
