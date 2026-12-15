/- Reading edition
Bounds squared subspace distance by the uniform profile error squared times depth and
logarithmic measure, and proves nonnegativity of the integrated squared difference.
-/

module
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
import P.AuxiliaryBounds.D.DyadicWindowApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem subspace_dist_sq_le_uniform_error {a a' : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (ha' : IsDecreasingProfile n a') {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ admissibleInterval p, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    logDistanceSq2 p n a a' ≤ n * (δ ^ 2 * (logMeasure p).real Set.univ) := by
  have hm : ∀ m ∈ Finset.range n, weightDistSq p (ZeroEstimates.cut2 p (a m)) (ZeroEstimates.cut2 p (a' m)) ≤ δ ^ 2 * (logMeasure p).real Set.univ := by
    intro m _
    have hWeightDiffSqLe : ∀ μ, (((ZeroEstimates.cut2 p (a m) μ : ℝ≥0) : ℝ) - (ZeroEstimates.cut2 p (a' m) μ : ℝ≥0)) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h m μ hμ) 2
      · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero]
        nlinarith [sq_nonneg δ]
    calc weightDistSq p (ZeroEstimates.cut2 p (a m)) (ZeroEstimates.cut2 p (a' m))
        ≤ ∫ _μ, δ ^ 2 ∂logMeasure p := by
          unfold weightDistSq
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hWeightDiffSqLe)
      _ = δ ^ 2 * (logMeasure p).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc logDistanceSq2 p n a a' ≤ ∑ _m ∈ Finset.range n, δ ^ 2 * (logMeasure p).real Set.univ := Finset.sum_le_sum hm
    _ = n * (δ ^ 2 * (logMeasure p).real Set.univ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem integrated_square_difference_nonneg (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ integratedSquareDifference p n N a c := by
  unfold integratedSquareDifference
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  refine setIntegral_nonneg (by unfold admissibleInterval; exact measurableSet_Ioo) fun μ hμ => ?_
  have h := deficit_le_cap (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ positiveWeightExcess N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (positiveWeightExcess N (a - c) m μ : ℝ) ≤ scaledNormalizedWeight N (a - c) m μ := by exact_mod_cast h
  nlinarith

end ZeroEstimates.Cone.SaturatedFiltration
