/- Reading edition
Decomposes the block minimum Gram of a profile against an interlaced decreasing pair into
a residual term plus weighted contributions of window indicator profiles.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition
public import P.AuxiliaryBounds.C.CutOutMeasurableBounded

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

theorem block_min_gram_decomp (hW : StandardWindowConventions) (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ}
    {U : ι → Set ℝ} (hU : isFineWindowPartition p δ' f U) {b : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) :
    blockMinGram p n b C = blockMinGram p n b (correctedLowerProfile n U A C) +
      ∑ q ∈ Finset.range n ×ˢ Finset.univ,
        (cellSlope n U A C q.1 q.2 : ℝ) * blockMinGram p n b (prefixProfile q.1 (indicatorWeight (U q.2))) := by
  have hWindowMeasurable : MeasurableSet (admissibleInterval p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨hpos, hUI, -⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  have hφ := correctedLowerProfile_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  unfold blockMinGram
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hH, hHb⟩ := GeneralPosition2.measurable_and_bounded_cutOut hWindowMeasurable hb j
  obtain ⟨hP, hPb⟩ := GeneralPosition2.measurable_and_bounded_cutOut hWindowMeasurable hφ j
  have e := GeneralPosition2.logInner_add_sum_smul (p := p) (Finset.range n ×ˢ Finset.univ)
    (fun q => cellSlope n U A C q.1 q.2) hH hHb hP hPb
    (g := fun q => ZeroEstimates.cut2 p (prefixProfile q.1 (indicatorWeight (U q.2)) j))
    (fun q _ => (GeneralPosition2.measurable_and_bounded_cutOut hWindowMeasurable (isDecreasingProfile_of_subwindow (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).1)
    (fun q _ => (GeneralPosition2.measurable_and_bounded_cutOut hWindowMeasurable (isDecreasingProfile_of_subwindow (n := q.1) hW (hU.1 q.2) (hUI q.2) le_rfl) j).2)
  trans weightInner p (ZeroEstimates.cut2 p (b j)) (ZeroEstimates.cut2 p (correctedLowerProfile n U A C j) +
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, cellSlope n U A C q.1 q.2 • ZeroEstimates.cut2 p (prefixProfile q.1 (indicatorWeight (U q.2)) j))
  · congr 1
    funext μ
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZeroEstimates.cut2]
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [Set.indicator_of_mem hμ]
      rw [← profile_reconstruct_eq hU.2.1 hpos hU.2.2.1 hAC j μ]
      unfold tailProfile weightedIndicatorSum2
      rw [Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [prefixProfile]
      split_ifs <;> simp
    · simp [Set.indicator_of_notMem hμ]
  · rw [e]

end ZeroEstimates.Cone.WindowPartition
