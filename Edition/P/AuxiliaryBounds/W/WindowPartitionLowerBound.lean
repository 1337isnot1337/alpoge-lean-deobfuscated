/- Reading edition
Shows that the log inner product with cut-out weights is additive. Combines this with fine
window partitions of interleaved decreasing profiles to give a lower bound for a weighted
cone pairing.
-/

module
public import P.AuxiliaryBounds.W.WindowBlockPairingLowerBound
public import P.AuxiliaryBounds.W.WindowPartitionGramDecomposition
public import P.AuxiliaryBounds.W.WindowPartitionLogInnerBound
public import P.AuxiliaryBounds.F.FineWindowCellLowerBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem log_inner_cut_out_add (hW : StandardWindowConventions) {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {boundF boundG2 boundH : ℝ} (hbf : ∀ μ ∈ admissibleInterval p, (f μ : ℝ) ≤ boundF) (hbg : ∀ μ ∈ admissibleInterval p, (g μ : ℝ) ≤ boundG2)
    (hHLe8 : ∀ μ, (h μ : ℝ) ≤ boundH) :
    weightInner p (ZeroEstimates.cut2 p (f + g)) h = weightInner p (ZeroEstimates.cut2 p f) h + weightInner p (ZeroEstimates.cut2 p g) h := by
  have hWindowMeas3 : MeasurableSet (admissibleInterval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hint : ∀ {u : ℝ → ℝ≥0} {boundU : ℝ}, Measurable u → (∀ μ ∈ admissibleInterval p, (u μ : ℝ) ≤ boundU) →
      Integrable (fun μ => (ZeroEstimates.cut2 p u μ : ℝ) * h μ) (logMeasure p) := by
    intro u boundU hu hbu
    refine integrable_of_bounded ((hu.indicator hWindowMeas3).coe_nnreal_real.mul hh.coe_nnreal_real) (max boundU 0 * boundH)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (ZeroEstimates.cut2 p u μ : ℝ) ≤ max boundU 0 := by
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (hHLe8 μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have hCutOutAdd : ZeroEstimates.cut2 p (f + g) = ZeroEstimates.cut2 p f + ZeroEstimates.cut2 p g := Set.indicator_add' _ _ _
  unfold weightInner
  rw [hCutOutAdd]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

theorem window_partition_lower_bound (hW : StandardWindowConventions) (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {boundA : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ boundA)
    {J : Type} [Fintype J] {reduceMap : J → ℕ → ℝ → ℝ≥0} {weightBound7 : ℝ≥0} (hWeightLe10 : ∀ j m μ, reduceMap j m μ ≤ weightBound7)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (hDeltaNonneg10 : 0 ≤ δ') {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n (reduceMap j)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hkAux4 : ε ≤ 1)
    (hDeltaBound23 : δ' * (n * (weightBound7 * p * (logMeasure p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + boundA * p) + (2 * n + 3) * boundA * p ^ 2) * (logMeasure p).real Set.univ)) ≤ δ) :
    blockMinGram p n (a + reduceMap j) C +
        ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (reduceMap j m + ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) ≤
      blockMinGram p n (a + reduceMap j) (correctedLowerProfile n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (cellSlope n U A C q.1 q.2 : ℝ) *
          (blockMinGram p n (a + reduceMap j) (prefixProfile q.1 (indicatorWeight (U q.2))) + weightInner p (ZeroEstimates.cut2 p (reduceMap j q.1)) (indicatorWeight (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := isDecreasingProfile_add2 ha hc
  rw [block_min_gram_decomp hW hA hC hAC hU hb]
  have hWindowMeas3 : MeasurableSet (admissibleInterval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hsplit : ∀ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (reduceMap j m + ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) =
      weightInner p (ZeroEstimates.cut2 p (reduceMap j m)) (ZeroEstimates.cut2 p (A m - C m)) + weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) := by
    intro m _
    refine log_inner_cut_out_add hW (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator hWindowMeas3) (boundF := weightBound7) (boundG2 := p)
      (boundH := boundA) (fun μ _ => by exact_mod_cast hWeightLe10 j m μ)
      (fun μ hμ => by
        rw [hW.1 p] at hμ
        exact ((hρ j m).2 μ (by rw [hW.1 p]; exact hμ)).trans hμ.2.le) fun μ => ?_
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      exact_mod_cast tsub_le_self.trans (hBA m μ)
    · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hLogInnerLe : ∀ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (reduceMap j m)) (ZeroEstimates.cut2 p (A m - C m)) ≤
      ∑ i, (cellSlope n U A C m i : ℝ) * weightInner p (ZeroEstimates.cut2 p (reduceMap j m)) (indicatorWeight (U i)) +
        δ' * (weightBound7 * p * (logMeasure p).real Set.univ) := fun m hm =>
    log_inner_le_partition_sum hW hA hC hAC hDeltaNonneg10 hU (Finset.mem_range.1 hm) (hc.1 m) (hWeightLe10 j m)
  have hScaledLogInnerLe : ∀ m ∈ Finset.range n, (1 - 4 * n * ε) * weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) ≤
      ∑ i, (cellSlope n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + boundA * p) + (2 * n + 3) * boundA * p ^ 2) * (logMeasure p).real Set.univ) :=
    fun m hm => cell_pairing_lower_bound hW hA hC hAC hBA hρ hDeltaNonneg10 hU (Finset.mem_range.1 hm) j hε0 hkAux4
  have s1 := Finset.sum_le_sum hLogInnerLe
  have s2 := Finset.sum_le_sum hScaledLogInnerLe
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellSlope n U A C q.1 q.2 : ℝ) *
        (blockMinGram p n (a + reduceMap j) (prefixProfile q.1 (indicatorWeight (U q.2))) + weightInner p (ZeroEstimates.cut2 p (reduceMap j q.1)) (indicatorWeight (U q.2)) +
          ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (cellSlope n U A C q.1 q.2 : ℝ) * blockMinGram p n (a + reduceMap j) (prefixProfile q.1 (indicatorWeight (U q.2))) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (cellSlope n U A C q.1 q.2 : ℝ) * weightInner p (ZeroEstimates.cut2 p (reduceMap j q.1)) (indicatorWeight (U q.2)) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellSlope n U A C q.1 q.2 : ℝ) *
          (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        (cellSlope n U A C q.1 q.2 : ℝ) * weightInner p (ZeroEstimates.cut2 p (reduceMap j q.1)) (indicatorWeight (U q.2)) =
      ∑ m ∈ Finset.range n, ∑ i, (cellSlope n U A C m i : ℝ) * weightInner p (ZeroEstimates.cut2 p (reduceMap j m)) (indicatorWeight (U i)) :=
    Finset.sum_product _ _ _
  have hProductSum : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (cellSlope n U A C q.1 q.2 : ℝ) *
        (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U q.2)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ m ∈ Finset.range n, ∑ i, (cellSlope n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) *
          weightMass p (indicatorWeight (U i)) * (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) :=
    Finset.sum_product _ _ _
  have hScaledLogInnerSumEq : (1 - 4 * n * ε) * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) =
      ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) := by ring
  have hErrorSum : (n : ℝ) * (δ' * (weightBound7 * p * (logMeasure p).real Set.univ)) +
      n * (δ' * (((1 + 4 * n) * (p ^ 2 + boundA * p) + (2 * n + 3) * boundA * p ^ 2) * (logMeasure p).real Set.univ)) =
      δ' * (n * (weightBound7 * p * (logMeasure p).real Set.univ +
        ((1 + 4 * n) * (p ^ 2 + boundA * p) + (2 * n + 3) * boundA * p ^ 2) * (logMeasure p).real Set.univ)) := by ring
  rw [e1, e2, hProductSum]
  linarith

end ZeroEstimates.Cone.WindowPartition
