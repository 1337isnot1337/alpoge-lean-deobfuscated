/- Reading edition
Shows finite box sums preserve membership in the fixed polar set and fixedness by
stabilizers, and states a local cover estimate built from section data over a Galois
number field.
-/

module
public import P.AuxiliaryBounds.C.CapPairingAndErrorBudget
public import P.AuxiliaryBounds.I.IndependentPartitionBusemannCost
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.PolarCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inFixedPolar_finsetBoxSum (w : Setup2 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem fixedByStabilizer_finsetBoxSum2 (w : Setup2 L) {Δ : Type} {Z : SampleDomain → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeCoordinates.Invariant2 Z (u i)) : PrimeCoordinates.Invariant2 Z (coneSum s u) := by
  intro g hg
  rw [smul_finset_box_sum]
  unfold coneSum
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end ZeroEstimates.Field.Quantitative2.LowerBound.PolarCover

namespace ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem cover_local_estimate {c c₂ cF : ℕ} (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ)
    (hC : SphereCapInput w c sc g σ iA tA S q X V Ps s) (U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps) (p : Place2 L) :
    letI := U.lv.modulusNeZero
    capPairingValue w J X V U.lv.basePoint6 s p ≤
      (w.stageFactor p).b (U.lv.Λ.point2 U.lv.copyPoints) ((w.stageFactor p).nu2 (mixedLiftPoint w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.modulusNeZero
  have hu := nondegenerate_pair_iff.mp U.lv.nondegenerate
  have hW := nondegenerate_family_iff.mp hu.1
  have hPointMapDet : ∀ γ, determinedBy (U.lv.copyPoints γ) (fun o γ' => U.lv.copyPoints γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : InFixedPolar (U.lv.Λ.point2 U.lv.copyPoints) :=
    PolarCover.inFixedPolar_finsetBoxSum w _ fun γ _ => U.lv.Λ.outputNode γ _ (hW.1 γ)
  have hFixedByStab : PrimeCoordinates.Invariant2 (fun o γ' => U.lv.copyPoints γ' o) (U.lv.Λ.point2 U.lv.copyPoints) :=
    PolarCover.fixedByStabilizer_finsetBoxSum2 w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (hPointMapDet γ)
  have hE : ∀ α, determinedBy (fun o => p.1.ι (w.galoisIntegerLift 1 (X α) o)) (fun o γ' => U.lv.copyPoints γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.copyPoints (Sum.inl α) o = U.lv.copyPoints (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.pointMap_inl] at h2
    simp only [Setup2.galoisIntegerLift, h1]
  have hMutuallyIndep : mutuallyIndep (fun α o => p.1.ι (w.galoisIntegerLift 1 (X α) o)) := by
    refine ZeroEstimates.mutuallyIndep.of_determinedBy (nondegenerate_family_iff.mp hC.exists_uniform_multiplier_of_lifts).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [Setup2.galoisIntegerLift, h1]
  have key := Setup2.busemann_add_indep_le_add_log_card w p hu.1.1 hu.2.1 hu.2.2.symm hΛ hFixedByStab hE hMutuallyIndep (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold capPairingValue mixedLiftPoint
  rw [← U.lv.pointMap_decomposition]
  exact key

end ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
