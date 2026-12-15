/- Reading edition
Computes the level set of a profile concentrated at one Galois element and block, shows it
is dominated pointwise, and that boundedness is inherited.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.C.CellBlockCombinatorics

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SingleSpike
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem levelSet_spike_eq_ite (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.weightLevelSet (singleDepth τ i F) τ' k μ =
      if τ' = τ ∧ i < E.index7 ∧ k < F then (E.bandSet i).indicator 1 μ else 0 := by
  unfold ZeroDensityData2.weightLevelSet singleDepth
  by_cases hτ : τ' = τ
  · by_cases hi : i < E.index7
    · rw [Finset.sum_eq_single i]
      · by_cases hk : k < F <;> simp [hτ, hi, hk]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj
        have hji : j ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_range.1 hj)
        simp [hji]
  · rw [Finset.sum_eq_zero]
    · simp [hτ]
    · intro j _
      simp [hτ]

theorem levelSet_spike_le (E : ZeroDensityData2 L) (f : DepthProfile L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.weightLevelSet (singleDepth τ i (f τ i)) τ' k μ ≤ E.weightLevelSet f τ' k μ := by
  rw [levelSet_spike_eq_ite]
  by_cases hc : τ' = τ ∧ i < E.index7 ∧ k < f τ i
  · rw [if_pos hc, hc.1]
    unfold ZeroDensityData2.weightLevelSet
    calc (E.bandSet i).indicator 1 μ
        = (fun j => if k < f τ j then (E.bandSet j).indicator (1 : ℝ → ℝ≥0) μ else 0) i := by
          simp [hc.2.2]
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if k < f τ j then (E.bandSet j).indicator (1 : ℝ → ℝ≥0) μ else 0)
          (fun _ _ => zero_le) (Finset.mem_range.2 hc.2.1)
  · rw [if_neg hc]
    exact zero_le

theorem spike_bounded_profile (E : ZeroDensityData2 L) {m : ℕ} {f : DepthProfile L} (h : GaloisWeightFamily.On2 E.g m (E.weightLevelSet f))
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) : GaloisWeightFamily.On2 E.g m (E.weightLevelSet (singleDepth τ i (f τ i))) := by
  intro τ'
  obtain ⟨⟨-, -, -, hz⟩, -, h1⟩ := h τ'
  have hle := levelSet_spike_le E f τ i τ'
  refine ⟨⟨?_, ⟨1, fun k μ => (hle k μ).trans (h1 k μ)⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · intro k
    by_cases hc : τ' = τ ∧ i < E.index7 ∧ k < f τ i
    · have hf : E.weightLevelSet (singleDepth τ i (f τ i)) τ' k = (E.bandSet i).indicator 1 :=
        funext fun μ => by rw [levelSet_spike_eq_ite, if_pos hc]
      rw [hf]
      exact measurable_const.indicator (CellBlocks.measurableSet_cell_union E i)
    · have hf : E.weightLevelSet (singleDepth τ i (f τ i)) τ' k = 0 :=
        funext fun μ => by rw [levelSet_spike_eq_ite, if_neg hc]; rfl
      rw [hf]
      exact measurable_const
  · intro k μ
    rw [levelSet_spike_eq_ite, levelSet_spike_eq_ite]
    by_cases h2 : τ' = τ ∧ i < E.index7 ∧ k + 1 < f τ i
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, (Nat.lt_succ_self k).trans h2.2.2⟩]
    · rw [if_neg h2]
      exact zero_le
  · intro k hk
    funext μ
    exact le_antisymm ((hle k μ).trans (congrFun (hz k hk) μ).le) (zero_le)
  · intro k t _ μ hμ μ' hμ'
    rw [levelSet_spike_eq_ite, levelSet_spike_eq_ite]
    by_cases hc : τ' = τ ∧ i < E.index7 ∧ k < f τ i
    · rw [if_pos hc, if_pos hc]
      by_cases hti : t ∈ E.gradedFamily i
      · simp [Set.indicator_of_mem ((CellBlocks.mem_cell_union_iff_mem_block E hμ).2 hti),
          Set.indicator_of_mem ((CellBlocks.mem_cell_union_iff_mem_block E hμ').2 hti)]
      · simp [Set.indicator_of_notMem (fun h => hti ((CellBlocks.mem_cell_union_iff_mem_block E hμ).1 h)),
          Set.indicator_of_notMem (fun h => hti ((CellBlocks.mem_cell_union_iff_mem_block E hμ').1 h))]
    · rw [if_neg hc, if_neg hc]
  · intro k μ hμ
    rw [levelSet_spike_eq_ite]
    by_cases hc : τ' = τ ∧ i < E.index7 ∧ k < f τ i
    · rw [if_pos hc]
      refine Set.indicator_of_notMem (fun hp => ?_) _
      simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨t, ht, hμt⟩ := hp
      exact hμ t (CellBlocks.lt_top_index_of_mem_block E ht hc.2.1) hμt
    · rw [if_neg hc]

end ZetaTheory.ZeroDensityData2.SingleSpike

end
