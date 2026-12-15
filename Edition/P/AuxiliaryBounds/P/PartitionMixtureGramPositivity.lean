/- Reading edition
Shows stabilizer-fixed elements are closed under finite sums and that, assuming band
approximants exist, reduced models pair nonnegatively with every partition mixture.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds
import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
import P.AuxiliaryBounds.N.NondegeneratePairToolkit
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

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

theorem fixed_by_stabilizer_finset_sum (w : Setup2 L) {Δ : Type} {Z : SampleDomain → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeCoordinates.Invariant2 Z (u i)) : PrimeCoordinates.Invariant2 Z (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List ι, (∀ i ∈ l, PrimeCoordinates.Invariant2 Z (u i)) →
      PrimeCoordinates.Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact action_zero g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact TowerApproximation.fixed_box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem gram_nonneg_partition_mixture (hH : BandApproximantExists L) :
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
      ∀ C, IsPartitionMixture w p W C → 0 ≤ pairing2 (w.restrictValue p (Λ.point2 X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 _ _ _ hHyp _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.isDense w.toLocalExpansionData.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set xTransposed : SampleDomain → ∀ γ, ResidueVector w.D (AlgNumbers γ) := fun o γ => X γ o with hXAux6
  set wTransposed : SampleDomain → κ → ResidueVector w.D ω := fun o α => W α o with hWAux2
  have hIndep : Indep xTransposed wTransposed := Uniform2.linear_independent_of_cover (E := xTransposed) (E' := wTransposed) hG.nondegeneratePair
  have hU : ∀ γ, Uniform2 (X γ) := fun γ => ((nondegenerate_family_iff (E := X)).mp hG.hNondegenerate).1 γ
  set y := Λ.point2 X with hy
  have hFixed : PrimeCoordinates.Invariant2 xTransposed y := by
    rw [hy]; unfold ZeroEstimates.Field.Quantitative2.Setup2.StructuralData.point2
    exact fixed_by_stabilizer_finset_sum w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have hLoc : Loc wTransposed := SignedDigitExpansion.Is.compare_of_coordinate_dependence hHyp
  have hGramNonneg : ∀ i, 0 ≤ pairing2 (w.restrictValue p y) (partitionValue (w.A.res p.1.P) fun o => f i (wTransposed o)) := by
    intro i
    have hI : Indep xTransposed (fun o => f i (wTransposed o)) :=
      hIndep.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : pairing2 y (partitionValue w.W fun o => f i (wTransposed o)) = 0 := (gram_partition_pair_of_indep (W := w.W) hI hFixed).2
    have hle : pairing2 y (partitionValue w.W fun o => f i (wTransposed o)) ≤
        pairing2 (w.toLocalExpansionData.restrictValue p y) (w.toLocalExpansionData.restrictValue p (partitionValue w.W fun o => f i (wTransposed o))) :=
      (Filtration2.inner_le_map_and_norm_map _ (fun S => (w.toLocalExpansionData.res p).dim_red S) (w.toLocalExpansionData.res p).red_top _ _).1
    have hloc : Loc fun o => f i (wTransposed o) := hLoc.comp (f i)
    rw [ZeroEstimates.Field.Quantitative2.LowerBound.reduce_partitionElement w.toLocalExpansionData p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (PrimeCoordinates.sum_inner_le_inner_finset_box_sum (w.restrictValue p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [MetricCone.inner_smul_right2]
  exact mul_nonneg (s i).2 (hGramNonneg i)

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
