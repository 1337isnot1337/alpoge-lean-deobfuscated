/- Reading edition
Shows that suitable finite box sums are invariant under reindexing and that their Gram
pairings and squared distances decompose into coordinate sums.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
import P.ZeroEstimates.I.IndependentBoxSumPythagoreanIdentities
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

theorem finset_box_sum_reindex_of_flat {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y : ν → w.W.M.F) (hy : ∀ i, InFixedPolar (y i)) (hf : ∀ i, Invariant2 (X i) (y i))
    {ν' : Type} [Fintype ν'] (e : ν' ≃ ν) : coneSum Finset.univ (y ∘ e) = coneSum Finset.univ y := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨K, hK, hKSpec, -⟩ := exists_flatSubcone_of_indep (W := w.W) hI (x := y) (fun i => ⟨hy i, hf i⟩)
  have hm := hK.cone_sum_map e.toEmbedding (t := Finset.univ) (u := y) (fun i _ => hKSpec (e i))
  rw [Finset.map_univ_equiv] at hm
  exact hm.symm


theorem gram_finset_box_sum {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, InFixedPolar (y i)) (hy' : ∀ i, InFixedPolar (y' i))
    (hf : ∀ i, Invariant2 (X i) (y i)) (hf' : ∀ i, Invariant2 (X i) (y' i)) :
    pairing2 (coneSum Finset.univ y) (coneSum Finset.univ y') = ∑ i, pairing2 (y i) (y' i) := by
  have hI : mutuallyIndep X := (nondegenerate_family_iff.mp hX).2
  haveI := w.toExt.isDense
  obtain ⟨-, -, hip, -⟩ := indep_sum_with_extra_factor (W := w.W) (Z' := fun _ : SampleDomain => ()) hI
    (FiniteProbability.indep_const_unit (Loc.stack hI.1)) (fun i => ZeroEstimates.Field.Quantitative2.LocalExpansion2.fixed_polar_set_tangent_realization w.toLocalExpansionData (X i))
    (fun i x hx => ⟨hx.2, hx.1⟩) (x := y) (x' := y') (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)
    (y := 0) (y' := 0) (ImportedChain.fixedByStabilizer_zero _) (ImportedChain.fixedByStabilizer_zero _)
  simpa [pairing2] using hip


theorem dist_sq_finset_box_sum_of_flat {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, SampleDomain → Γ i} (hX : Uniform2 (fun o i => X i o)) (y y' : ν → w.W.M.F) (hy : ∀ i, InFixedPolar (y i)) (hy' : ∀ i, InFixedPolar (y' i))
    (hf : ∀ i, Invariant2 (X i) (y i)) (hf' : ∀ i, Invariant2 (X i) (y' i)) :
    dist (coneSum Finset.univ y) (coneSum Finset.univ y') ^ 2 = ∑ i, dist (y i) (y' i) ^ 2 :=
  ZeroEstimates.Field.Quantitative2.box_sum_dist_sq_eq_sum w.toLocalExpansionData (nondegenerate_family_iff.mp hX).2 y y' (fun i => ⟨hf i, hy i⟩) (fun i => ⟨hf' i, hy' i⟩)


end ZetaTheory.RealizationSystem
