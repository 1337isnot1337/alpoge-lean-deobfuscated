/- Reading edition
Matches the partition elements of split-prefix tuples and target-prefix tuples, builds
flat subcones splitting both families, and rewrites both the split-plus-complement sum and
the augmented descent sum in common telescoped form.
-/

module

public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.F.FlatSubconeAbelSummation
public import P.Zeta.S.SplitFamilyFlatSubcone

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.TelescopedRecombination
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

def splitPrefixTuple (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m) (j : ℕ) :=
  fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))

def targetPrefixTuple (F : E.DescentStepData) (j : ℕ) := fun ω => (F.X.upper_companion (j + 1) ω, F.X.V ω, F.X.A ω)

theorem partition_splitPrefix_eq_targetPrefix (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m)
    (hC : determinedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hVADeterminedByHC : determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j : ℕ} (hj : j < F.S.r) : partitionValue E.w.W (splitPrefixTuple F C j) = partitionValue E.w.W (targetPrefixTuple F j) := by
  have h1 := Local2.ModularCascade.Construction3.prefixMod_determinedBy_delta F.X j hj
  have h2 := Local2.ModularCascade.Construction3.delta_determinedBy_prefixMod F.X j hj
  have hH := Local2.ModularCascade.Construction3.H_determinedBy_V_A F.X
  apply partitionElement_eq_of_refines
  · intro ω ω' h
    simp only [targetPrefixTuple, Prod.mk.injEq] at h
    have e2 := h2 ω ω' (by simp only [Prod.mk.injEq]; exact h)
    simp only [Prod.mk.injEq] at e2
    have hHAtPair := hH ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    have hCAtPair := hC ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    simp only [splitPrefixTuple, Prod.mk.injEq]
    exact ⟨e2.1, hHAtPair, hCAtPair⟩
  · intro ω ω' h
    simp only [splitPrefixTuple, Prod.mk.injEq] at h
    have hPairAux4 := hVADeterminedByHC ω ω' (by simp only [Prod.mk.injEq]; exact h.2)
    simp only [Prod.mk.injEq] at hPairAux4
    have e1 := h1 ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.1, hPairAux4⟩)
    simp only [Prod.mk.injEq] at e1
    simp only [targetPrefixTuple, Prod.mk.injEq]
    exact e1

theorem exists_flatSubcone_splitPrefix (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m)
    (hU : Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : determinedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hVADeterminedByHC : determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, FlatSubcone 𝒦 ∧ (∀ i < F.S.r, partitionValue E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, partitionValue E.w.W (F.X.H i) ∈ 𝒦) ∧ partitionValue E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, partitionValue E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = partitionValue E.w.W (F.X.δ j) ⊞₂ partitionValue E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, partitionValue E.w.W (splitPrefixTuple F C j) = coneSum (Finset.range (j + 1)) (fun i => partitionValue E.w.W (F.X.δ i)) ⊞₂
        (coneSum (Finset.range F.S.r) (fun i => partitionValue E.w.W (F.X.H i)) ⊞₂ partitionValue E.w.W C) :=
  SplitFamilyFlatCone.exists_flatSubcone_split_family F C hU hC hVADeterminedByHC

theorem split_box_complement_eq_telescoped (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m)
    (hU : Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : determinedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hVADeterminedByHC : determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    splitProfileTower F ⊞₂ complementTowerSum F C =
      coneSum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • partitionValue E.w.W (splitPrefixTuple F C j) := by
  classical
  obtain ⟨𝒦, h, hδ, hH, hCBound, hNondeg, hKSpec⟩ := exists_flatSubcone_splitPrefix F C hU hC hVADeterminedByHC
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.shift_zero6 j (F.r_eq ▸ hj)
  let d : ℕ → E.w.W.M.F := fun i => if i < F.S.r then partitionValue E.w.W (F.X.δ i) else 0
  let e : ℕ → E.w.W.M.F := fun i => if i < F.S.r then partitionValue E.w.W (F.X.H i) else 0
  have hd : ∀ i, d i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [d, hi, ↓reduceIte]; exact hδ i hi
    · simp only [d, hi, ↓reduceIte]; exact h.zero
  have he : ∀ i, e i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [e, hi, ↓reduceIte]; exact hH i hi
    · simp only [e, hi, ↓reduceIte]; exact h.zero
  have key := FlatConeAbelSummation.abel_summation_split_complement h hd he hCBound F.σ F.hAnti2 h0
  have eT : splitProfileTower F = coneSum (Finset.range F.S.r) fun j => (F.σ j).toNNReal • (d j ⊞₂ e j) := by
    rw [DigitPartitionGeometry.box_sum_range_eq_fin h fun i _ => h.smul _ _ (h.box _ (hd i) _ (he i))]
    unfold splitProfileTower
    refine DigitPartitionGeometry.finsetBoxSum_congr fun j _ => ?_
    simp only [d, e, j.isLt, ↓reduceIte]
    rw [hNondeg j j.isLt]
  have eA : complementTowerSum F C = (coneSum (Finset.range F.S.r) fun j => (F.σ 0 - F.σ j).toNNReal • e j) ⊞₂
      (F.σ 0).toNNReal • partitionValue E.w.W C := by
    rw [DigitPartitionGeometry.box_sum_range_eq_fin h fun i _ => h.smul _ _ (he i)]
    unfold complementTowerSum
    congr 1
    refine DigitPartitionGeometry.finsetBoxSum_congr fun j _ => ?_
    simp only [e, j.isLt, ↓reduceIte]
  rw [eT, eA, key]
  refine DigitPartitionGeometry.finsetBoxSum_congr fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [hKSpec j hj']
  congr 2
  · exact DigitPartitionGeometry.finsetBoxSum_congr fun i hi => by
      simp only [d, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hj', ↓reduceIte]
  · congr 1
    exact DigitPartitionGeometry.finsetBoxSum_congr fun i hi => by simp only [e, Finset.mem_range.1 hi, ↓reduceIte]

theorem exists_flatSubcone_targetPrefix (F : E.DescentStepData) :
    ∃ 𝒦 : Set E.w.W.M.F, FlatSubcone 𝒦 ∧ (∀ j < F.S.r, partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7) ∈ 𝒦) ∧
      partitionValue E.w.W F.X.V ∈ 𝒦 ∧ partitionValue E.w.W F.X.A ∈ 𝒦 ∧
      ∀ j < F.S.r, partitionValue E.w.W (targetPrefixTuple F j) = partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7) ⊞₂ (partitionValue E.w.W F.X.V ⊞₂ partitionValue E.w.W F.X.A) := by
  obtain ⟨𝒦, h, hr, hWitness, ha⟩ := BaseDigitsFlatCone.exists_flatSubcone_digits_V_A F
  refine ⟨𝒦, h, fun j hj => ?_, hWitness, ha, fun j _ => TruncPartitionDecomp.partition_trunc_V_A_eq_box_sum F j⟩
  rw [TruncPartitionDecomp.partition_low_digits_eq_factor_trunc]
  exact hr j hj

theorem augmentedDescentSum_eq_telescoped (F : E.DescentStepData) :
    augmentedDescentSum F = coneSum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • partitionValue E.w.W (targetPrefixTuple F j) := by
  obtain ⟨𝒦, h, hg, hWitness, ha, hsplit⟩ := exists_flatSubcone_targetPrefix F
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.shift_zero6 j (F.r_eq ▸ hj)
  have hva : partitionValue E.w.W F.X.V ⊞₂ partitionValue E.w.W F.X.A ∈ 𝒦 := h.box _ hWitness _ ha
  have hG : (coneSum (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7))
      ∈ 𝒦 := FlatConeAbelSummation.finsetBoxSum_mem h fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))
  rw [DigitPartitionGeometry.finsetBoxSum_congr (v := fun j => (F.σ j - F.σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) F.X.baseCoord7) ⊞₂
      (F.σ j - F.σ (j + 1)).toNNReal • (partitionValue E.w.W F.X.V ⊞₂ partitionValue E.w.W F.X.A)) fun j hj => by
        rw [hsplit j (Finset.mem_range.1 hj), smul_box],
    DigitPartitionGeometry.finsetBoxSum_box h (fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))) (fun j _ => h.smul _ _ hva),
    FlatConeAbelSummation.finsetBoxSum_smul_const h hva, Finset.range_eq_Ico, FlatConeAbelSummation.sum_step_formula F.σ F.hAnti2 h0 (Nat.zero_le _),
    ← Finset.range_eq_Ico]
  unfold augmentedDescentSum DescentStepData.digitPartitionSum ZeroDensityData2.piSuffixProd
  rw [← F.r_eq, smul_box]
  exact h.box_assoc2 hG (h.smul _ _ hWitness) (h.smul _ _ ha)

end ZetaTheory.ZeroDensityData2.DescentStepComparison.TelescopedRecombination

end
