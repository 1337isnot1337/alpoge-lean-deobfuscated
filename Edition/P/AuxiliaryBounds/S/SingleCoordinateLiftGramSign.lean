/- Reading edition
Shows, under a band approximation hypothesis, that replacing one coordinate of a lift by
independent fresh data yields a nonpositive Gram pairing with the partition element.
-/

module
public import P.AuxiliaryBounds.I.IndependentSphereCapReplacement
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.LiftUpdateGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem in_fixed_polar_finset_box_sum (w : Setup2 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, InFixedPolar (u i)) : InFixedPolar (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, InFixedPolar (u i)) → InFixedPolar ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.isDense
      exact AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.zero_inFixedPolar
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.polar_weighted_box w.toLocalExpansionData.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem fixed_by_stabilizer_finset_box_sum3 (w : Setup2 L) {Δ : Type} {Z : SampleDomain → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeCoordinates.Invariant2 Z (u i)) : PrimeCoordinates.Invariant2 Z (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, PrimeCoordinates.Invariant2 Z (u i)) →
      PrimeCoordinates.Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact action_zero g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact TowerApproximation.fixed_box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem gram_update_lift_nonpos (hH : BandApproximantExists L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IsAdmissibleExtension N), (∀ α, K.IsAdmissibleModulus4 (N α)) →
    ∀ (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) {Δ : Type} [Fintype Δ] (X : SampleDomain → Δ), Uniform2 X →
      Uniform2 (fun o => fun α : {α // α ≠ α₀} => coordFamily2 α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => coordFamily2 α o) X →
    ∀ L₀ : SampleDomain → ResidueVector w.D (N α₀), Uniform2 L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => coordFamily2 α o)) →
      pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions N hN (Function.update coordFamily2 α₀ L₀))) (partitionValue (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g cardBound σ p κ _ _ K α₀ N _ hN _ coordFamily2 Δ _ X hNondeg hXSpec hXAux L₀ hLZero hLZeroAux => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.isDense w.toLocalExpansionData.toExt
  set coordFun : SampleDomain → ∀ α : {α // α ≠ α₀}, ResidueVector w.D (N α) := fun o α => coordFamily2 α o with hRestrictedFamilyDef
  set updatedFam := Function.update coordFamily2 α₀ L₀ with hUpdatedFamilyDef
  set T : SampleDomain → ∀ α, ResidueVector w.D (N α) := fun o α => updatedFam α o with hT
  have h1 : Indep L₀ (pair2 X coordFun) := hLZeroAux
  have h2 : Indep X (pair2 L₀ coordFun) := (Indep.box_assoc2 h1 hXAux.symm).2
  have hAdapted : determinedBy T (pair2 L₀ coordFun) := by
    intro o o' h
    simp only [pair2, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, hUpdatedFamilyDef, Function.update_self, h.1]
    · simp only [hT, hUpdatedFamilyDef, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have hIndepXT : Indep X T := h2.mono (fun _ _ h => h) hAdapted
  obtain ⟨B, hBX, hBSpec⟩ := Uniform2.exists_representative_of_blocks hNondeg hIndepXT
  have hunif : ∀ α, Uniform2 (updatedFam α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [hUpdatedFamilyDef] using hLZero
    · rw [hUpdatedFamilyDef, Function.update_of_ne hα]
      exact ((nondegenerate_family_iff (E := fun α : {α // α ≠ α₀} => coordFamily2 α.1)).mp hXSpec).1 ⟨α, hα⟩
  set y := K.U.sumAdmissibleExtensions N hN updatedFam with hy
  have hY : InFixedPolar y := by
    rw [hy]; unfold ZeroEstimates.Field.Quantitative2.Setup2.UniformScaleFamily.sumAdmissibleExtensions
    exact in_fixed_polar_finset_box_sum w _ fun α _ => (K.U.familyOfModulus α (N α) _ _).outputNode (updatedFam α) (hunif α)
  have hYT : PrimeCoordinates.Invariant2 T y := by
    rw [hy]; unfold ZeroEstimates.Field.Quantitative2.Setup2.UniformScaleFamily.sumAdmissibleExtensions
    exact fixed_by_stabilizer_finset_box_sum3 w _ fun α _ =>
      ((K.U.familyOfModulus α (N α) _ _).fix (updatedFam α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = partitionValue w.W X := SignedDigitExpansion.Is.top (W := w.W) hBX
  have hTopRel : Filtration2.IsOpposite (B.top w.W) (B.neg2 w.W) := top_neg_isOpposite w.toLocalExpansionData B
  have hTop : InAdaptedPathRange w.toLocalExpansionData (B.top w.W) := htop ▸ partition_element_output hBX.compare_of_coordinate_dependence
  have hNegProperty : InAdaptedPathRange w.toLocalExpansionData (B.neg2 w.W) := block_neg_output B
  have hk := orthogonality_of_coordinate_separation2 w.toLocalExpansionData B hY (Invariant2.agreeOff (W := w.W) hYT hBSpec)
  have hr : Filtration2.IsOpposite (w.toLocalExpansionData.restrictValue p (B.top w.W)) (w.toLocalExpansionData.restrictValue p (B.neg2 w.W)) := by
    simpa only [one_smul] using reduce_smul_top_neg_opposite w.toLocalExpansionData p B 1
  have hrk := reduce_preserves_cancel_gram_box w.toLocalExpansionData p hTop hNegProperty hTopRel hTopRel hk.1 hr
  have hResEq : w.restrictValue p (B.top w.W) = partitionValue (w.A.res p.1.P) X := by
    rw [htop]; exact reduce_partitionElement w.toLocalExpansionData p hNondeg.1
  rw [← hResEq]
  have := hrk.2.1
  rw [inner_comm y, hk.2.1] at this
  exact this.le

end ZeroEstimates.Field.Quantitative2.LowerBound.LiftUpdateGram
