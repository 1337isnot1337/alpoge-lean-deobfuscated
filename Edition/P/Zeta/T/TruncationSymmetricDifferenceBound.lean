/- Reading edition
Bounds the symmetric dimension difference of signed digit subspaces for two truncation
levels by the sum of dyadic tail dimension counts over components.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.T.TruncationOverlapIdentities

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.FiniteBasic2

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem truncation_symmDiff_le_tail_sum {k : ℕ} (z : Fin k → h.W.M.F) (b : ℕ) :
    (FiniteRankModel.size2 (stepTensor2 h (truncateAll h z (2 * b)) (2 * b)) -
        FiniteRankModel.size2 (stepTensor2 h (truncateAll h z (2 * b)) (2 * b) ⊓ stepTensor2 h (truncateAll h z b) (2 * b))) +
      (FiniteRankModel.size2 (stepTensor2 h (truncateAll h z b) (2 * b)) -
        FiniteRankModel.size2 (stepTensor2 h (truncateAll h z (2 * b)) (2 * b) ⊓ stepTensor2 h (truncateAll h z b) (2 * b))) ≤
      ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
        (FiniteRankModel.size2 ((z v).step (a : ℝ)) + 1 - FiniteRankModel.size2 ((z v).step (1 - (a : ℝ)))) := by
  apply le_of_eq
  rw [show stepTensor2 h (truncateAll h z (2 * b)) (2 * b) ⊓ stepTensor2 h (truncateAll h z b) (2 * b) =
      LocalModels.productSub (fun p : Fin k × Fin (2 * (2 * b)) =>
        ((z p.1).truncate2 ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ⊓
          ((z p.1).truncate2 (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))) from LocalModels.sigmaTensor_inf _ _]
  simp only [stepTensor2, truncateAll, LocalModels.rank_sigmaTensor]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => sum_truncation_overlap_eq_Ioc h (z v) b

end ZetaTheory.GridApproximation.Scatter.FiniteBasic2
