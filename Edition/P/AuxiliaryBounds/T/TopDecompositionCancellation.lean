/- Reading edition
Shows that cancellation on steps between two opposite filtrations is closed under finite
box sums and passes to locally determined variables, then combines these to show good
configurations cancel on residue partitions.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.Filtrations.O.OppositePairBoxCompatibility
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions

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

theorem cancelsOnSteps_finsetBoxSum3 {K : Type} [Field K] {W : EquivariantModel K} {Ξ targetElement : W.M.F} (hOpposite6 : Filtration2.IsOpposite Ξ targetElement)
    {ι : Type} (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Filtration2.CancelsOnSteps Ξ targetElement (u i)) :
    Filtration2.CancelsOnSteps Ξ targetElement (coneSum s u) := by
  apply Filtration2.IsOpposite.cancels_of_le_either hOpposite6
  have h₁ := sum_inner_le_inner_finset_box_sum Ξ s u
  have h₂ := sum_inner_le_inner_finset_box_sum targetElement s u
  have h₀ : ∑ i ∈ s, (pairing2 Ξ (u i) + pairing2 targetElement (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [inner_comm Ξ, inner_comm targetElement]; exact Filtration2.IsOpposite.admissible_of_choice hOpposite6 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [inner_comm (coneSum s u) Ξ, inner_comm (coneSum s u) targetElement]
  linarith

theorem isLocalOffBlock_of_determinedBy {B : SignedDigitExpansion} {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : B.isLocalOffBlock Z)
    (hf : determinedBy Z' Z) : B.isLocalOffBlock Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy => hf x y (hI hxy)⟩, fun x y hxy => hf x y (hc hxy)⟩

theorem cancelsOnSteps_partitionElement {w : Setup2 L} (p : Place2 L) {B : SignedDigitExpansion} {Γ Δ : Type} {Y : SampleDomain → Δ} (hBIs : B.Is Y)
    {Z : SampleDomain → Γ} (hDataZ : B.isLocalOffBlock Z) :
    Filtration2.CancelsOnSteps (B.top (w.A.res p.1.P)) (B.neg2 (w.A.res p.1.P)) (partitionValue (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.toLocalExpansionData.isDense
  have hTopNegCompatible : Filtration2.IsOpposite (B.top w.W) (B.neg2 w.W) := top_neg_isOpposite w.toLocalExpansionData B
  have hy : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (partitionValue w.W Z) :=
    (orthogonality_of_coordinate_separation2 w.toLocalExpansionData B (polar_partitionElement hDataZ.1) (Invariant2.agreeOff (partitionElement_fixedByStabilizer hDataZ.1) hDataZ)).1
  have htop : B.top w.W = partitionValue w.W Y := by
    have hB' : Setoid.ker Y = B.coord3 := hBIs
    unfold partitionValue SignedDigitExpansion.top
    rw [hB']
  have hu : InAdaptedPathRange w.toLocalExpansionData (B.top w.W) := by
    rw [htop]
    exact partition_element_output hBIs.compare_of_coordinate_dependence
  have hu' : InAdaptedPathRange w.toLocalExpansionData (B.neg2 w.W) := block_neg_output B
  have hr : Filtration2.IsOpposite (w.restrictValue p (B.top w.W)) (w.restrictValue p (B.neg2 w.W)) := by
    simpa only [one_smul] using reduce_smul_top_neg_opposite w.toLocalExpansionData p B 1
  have hk := (reduce_preserves_cancel_gram_box w.toLocalExpansionData p hu hu' hTopNegCompatible hTopNegCompatible hy hr).1
  rwa [reduce_top w.toLocalExpansionData p B, reduce_neg4 w.toLocalExpansionData p B, reduce_partitionElement w.toLocalExpansionData p hDataZ.1] at hk

theorem good_configuration_cancels_on_steps {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {k : RenamingGroup} {blockX blockW : SignedDigitExpansion}
    (hk : ∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) (hRenameW2 : ∀ α, rename2 k (W α) = W α)
    (hBX : blockX.Is (fun o α => X (pos α) o)) (hBlockW2 : blockW.Is (fun o α => W α o))
    (hLocalW : blockW.isLocalOffBlock (fun o γ => X γ o))
    (hLocalX2 : blockX.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    Filtration2.CancelsOnSteps (blockX.top (w.A.res p.1.P)) (blockX.neg2 (w.A.res p.1.P)) (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (W α)) t) ∧
      Filtration2.CancelsOnSteps (blockX.top (w.A.res p.1.P)) (blockX.neg2 (w.A.res p.1.P)) (blockW.top (w.A.res p.1.P)) := by
  have hInj : blockX.isLocalOffBlock (fun o α => W α o) :=
    isLocalOffBlock_of_determinedBy hLocalX2 fun o o' h => congrArg Prod.snd h
  have hTopNegCompatible : Filtration2.IsOpposite (blockX.top (w.A.res p.1.P)) (blockX.neg2 (w.A.res p.1.P)) := SignedDigitExpansion.of_equiv2 blockX
  refine ⟨?_, ?_⟩
  · unfold mixRows
    refine cancelsOnSteps_finsetBoxSum3 hTopNegCompatible _ fun α _ => hTopNegCompatible.compatible_smul ?_ _
    refine cancelsOnSteps_partitionElement p hBX (isLocalOffBlock_of_determinedBy hInj fun o o' h => ?_)
    show p.1.ι (w.galoisIntegerLift 1 (W α) o) = p.1.ι (w.galoisIntegerLift 1 (W α) o')
    have h2 : W α o = W α o' := congrFun h α
    simp only [Setup2.galoisIntegerLift, h2]
  · have htop : blockW.top (w.A.res p.1.P) = partitionValue (w.A.res p.1.P) (fun o α => W α o) := by
      have hB' : Setoid.ker (fun o α => W α o) = blockW.coord3 := hBlockW2
      unfold partitionValue SignedDigitExpansion.top
      rw [hB']
    rw [htop]
    exact cancelsOnSteps_partitionElement p hBX hInj

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.TopDecomposition
