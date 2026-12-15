/- Reading edition
Defines weighted indicator sums over disjoint cells and proves they underestimate profile
gaps, are measurable, and yield a corrected lower profile that remains decreasing.
-/

module
public import P.AuxiliaryBounds.F.FineWindowPartitionCorrection

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem weightedIndicatorSum_eq_zero (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : ∀ i, μ ∉ U i) : weightedIndicatorSum2 U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [indicatorWeight, Set.indicator_of_notMem (hμ i)]

omit [Fact p.Prime] in
theorem weightedIndicatorSum_of_mem (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {i : ι} {μ : ℝ}
    (hμ : μ ∈ U i) : weightedIndicatorSum2 U γ m μ = γ m i * μ.toNNReal := by
  unfold weightedIndicatorSum2
  rw [Finset.sum_eq_single i]
  · simp [indicatorWeight, Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ U j := fun h => Set.disjoint_left.1 (hPairwiseDisjoint2 hj) h hμ
    simp [indicatorWeight, Set.indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem cellSlope_mul_le {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    cellSlope n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold cellSlope
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i => (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have hMuNe : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ hMuNe

omit [Fact p.Prime] in
theorem filter_range_lt_eq_Ico (n j : ℕ) : (Finset.range n).filter (j < ·) = Finset.Ico (j + 1) n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

omit [Fact p.Prime] in
theorem weightedIndicatorSum_le_diff (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (m : ℕ) (μ : ℝ) :
    weightedIndicatorSum2 U (cellSlope n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [weightedIndicatorSum_of_mem hPairwiseDisjoint2 _ _ hi]
    by_cases hm : m < n
    · exact cellSlope_mul_le hm hi (hpos i μ hi)
    · simp [cellSlope, hm]
  · push_neg at hμ
    rw [weightedIndicatorSum_eq_zero _ _ hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem sum_filtered_tail_le (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = admissibleInterval p) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), weightedIndicatorSum2 U (cellSlope n U A C) m μ ≤ C j μ := by
  by_cases hSetEq10 : μ ∈ admissibleInterval p
  · rw [filter_range_lt_eq_Ico]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := weightedIndicatorSum_le_diff (A := A) (C := C) (n := n) hPairwiseDisjoint2 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ hSetEq10).1
        have h4 := (hAC j μ hSetEq10).2
        calc weightedIndicatorSum2 U (cellSlope n U A C) (j + 1) μ + ∑ m ∈ Finset.Ico (j + 1 + 1) n, weightedIndicatorSum2 U (cellSlope n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact zero_le
  · have hμ : ∀ i, μ ∉ U i := fun i hi => hSetEq10 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Finset.sum_eq_zero fun m _ => weightedIndicatorSum_eq_zero _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem profile_reconstruct_eq (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = admissibleInterval p) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    tailProfile n U (cellSlope n U A C) (correctedLowerProfile n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (sum_filtered_tail_le hPairwiseDisjoint2 hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem measurable_weightedIndicatorSum (hUMeasurable2 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (weightedIndicatorSum2 U γ m) := by
  unfold weightedIndicatorSum2
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (hUMeasurable2 i))

omit [Fact p.Prime] in
theorem correctedLowerProfile_decreasing (hC : IsDecreasingProfile n C) (hUMeasurable2 : ∀ i, MeasurableSet (U i))
    (hPairwiseDisjoint2 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = admissibleInterval p)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : IsDecreasingProfile n (correctedLowerProfile n U A C) := by
  obtain ⟨hCMeas, ⟨B, hB⟩, hCSpec, hCAux⟩ := hC
  refine ⟨fun j => (hCMeas j).sub (Finset.measurable_sum _ fun m _ => measurable_weightedIndicatorSum hUMeasurable2 _ m),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => ?_⟩
  · by_cases hSetEq10 : μ ∈ admissibleInterval p
    · by_cases hj : j + 1 < n
      · unfold correctedLowerProfile
        rw [filter_range_lt_eq_Ico n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← filter_range_lt_eq_Ico n (j + 1)]
        have hS := sum_filtered_tail_le (n := n) hPairwiseDisjoint2 hpos hUc hAC (j + 1) μ
        have hStep := sum_filtered_tail_le (n := n) hPairwiseDisjoint2 hpos hUc hAC j μ
        rw [filter_range_lt_eq_Ico n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← filter_range_lt_eq_Ico n (j + 1)] at hStep
        have h2 := weightedIndicatorSum_le_diff (A := A) (C := C) (n := n) hPairwiseDisjoint2 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ hSetEq10).1
        have h4 := (hAC j μ hSetEq10).2
        rw [le_tsub_iff_right hStep, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc weightedIndicatorSum2 U (cellSlope n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold correctedLowerProfile
        rw [hCAux (j + 1) (by omega)]
        simp
    · have hμ : ∀ i, μ ∉ U i := fun i hi => hSetEq10 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold correctedLowerProfile
      simp only [weightedIndicatorSum_eq_zero _ _ hμ, Finset.sum_const_zero, tsub_zero]
      exact hCSpec j μ
  · funext μ
    unfold correctedLowerProfile
    rw [hCAux j hj]
    simp

end ZeroEstimates.Cone.WindowPartition
