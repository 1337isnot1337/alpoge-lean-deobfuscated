/- Reading edition
Splits the model point of a graded family over a disjoint union index into two partial
sums, proving orthogonality of squared norms and that the second part is fixed by an
auxiliary variable.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.W.WeightedRowMixturesInFixedPolar
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.AuxiliaryBounds.I.ImportedChainScaleConstants
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem StructuralData.pointToModel_split_norm_sq {w : Setup2 L} {sc : InfiniteDepthScaling} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {AlgNumbers : κ ⊕ ι → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.StructuralData sc (κ ⊕ ι) AlgNumbers a o) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 (fun t γ => X γ t)) :
    Λ.point2 X = coneSum Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        coneSum Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      InFixedPolar (coneSum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      norm2 (coneSum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, norm2 (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      norm2 (Λ.point2 X) ^ 2 = ∑ γ, norm2 (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := nondegenerate_family_iff.1 hX
  have hx : ∀ γ, InFixedPolar (Λ.part γ (X γ)) ∧ Invariant2 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.outputNode γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := ZeroEstimates.Field.Ext.isDense w.toExt
  obtain ⟨𝒦, hKSpec, hmem, hN⟩ := exists_flatSubcone_of_indep hU.2 hx
  have hA : coneSum Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    hKSpec.finsetBoxSum_mem fun α _ => hmem _
  have hB : coneSum Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    hKSpec.finsetBoxSum_mem fun i _ => hmem _
  have hP : Λ.point2 X ∈ 𝒦 := hKSpec.finsetBoxSum_mem fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (ZeroEstimates.Field.Quantitative2.splitPowerCoordinates (h := w.toLocalExpansionData) hU.2 hx hx).2.1⟩
  · refine hKSpec.ext hP (hKSpec.box _ hA _ hB) fun z hz => ?_
    rw [hKSpec.add _ hA _ hB z hz, ZeroEstimates.Field.Quantitative2.Setup2.StructuralData.point2, hKSpec.sum_inner_le_inner_finset_box_sum hz fun γ _ => hmem γ, hKSpec.sum_inner_le_inner_finset_box_sum hz fun α _ => hmem _,
      hKSpec.sum_inner_le_inner_finset_box_sum hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have hPolarAndFixed : ∀ γ, InFixedPolar (v γ) ∧ Invariant2 (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨DigitPartitionGeometry.zero_inFixedPolar, ImportedChain.fixed_by_stabilizer_zero _⟩
      · exact hx _
    have hVMemK : ∀ γ, v γ ∈ 𝒦 := by
      rintro (α | i)
      · exact hKSpec.zero
      · exact hmem _
    have hBoxSumEqRight : coneSum Finset.univ v = coneSum Finset.univ (v ∘ Function.Embedding.inr) :=
      hKSpec.finsetBoxSum_embedding Function.Embedding.inr hVMemK (by
        rintro (α | i) h
        · rfl
        · exact absurd ⟨i, rfl⟩ h)
    have hr := (ZeroEstimates.Field.Quantitative2.splitPowerCoordinates (h := w.toLocalExpansionData) hU.2 hPolarAndFixed hPolarAndFixed).2.1
    rw [hBoxSumEqRight, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, norm2]

theorem StructuralData.right_part_fixed_by_aux {w : Setup2 L} {sc : InfiniteDepthScaling} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {AlgNumbers : κ ⊕ ι → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.StructuralData sc (κ ⊕ ι) AlgNumbers a o) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 (fun t γ => X γ t))
    {targetType : Type} (Z : SampleDomain → targetType) (hDataZ : ∀ i, ∃ f : targetType → ResidueVector w.D (AlgNumbers (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    Invariant2 Z (coneSum Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := nondegenerate_family_iff.1 hX
  refine (stabilizer_fixed_closed_subcone Z).1.coneSum fun i _ => ?_
  obtain ⟨f, hf⟩ := hDataZ i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
