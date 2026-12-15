/- Reading edition
Rewrites sums of step codimensions for bounded integer-step filtrations as moment deficits
and evaluates their triangular double sum.
-/

module
public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ConePoints
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem sum_prefix_sums_eq_weighted_sum (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j => by push_cast; ring
    simp_rw [Finset.sum_range_succ (fun d => ∑ j ∈ Finset.range (d + 1), a j), ih, e, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem sum_range_cast_eq_half_product (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_eq_top_of_le_neg_radius {x : M.F} {R : ℕ} (h : IsIntegerStep x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

theorem sum_step_codim_eq {x : M.F} {c : ℕ} (h : IsIntegerStep x c) :
    ∑ j ∈ Finset.range (2 * c), (M.mass2 - size2 (x.step (c - j))) = linearMomentDeficit x c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h.state_comparison_of_same_subset]
  delta linearMomentDeficit; push_cast; ring

theorem weighted_step_codim_sum_eq {x : M.F} {c : ℕ} (h : IsIntegerStep x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.mass2 - size2 (x.step (c - j))) = quadraticMomentDeficit x c := by
  have h2 := h.norm_sq_eq_weighted_step_sum
  have h4 : ∑ i ∈ Finset.range (2 * c), (2 * (c - i : ℝ) - 1) * size2 (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ Finset.range (2 * c), size2 (x.step (c - i)) -
        2 * ∑ i ∈ Finset.range (2 * c), (i : ℝ) * size2 (x.step (c - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_cast_eq_half_product]
  delta quadraticMomentDeficit; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.state_comparison_of_same_subset

theorem triangular_step_codim_sum_eq {x : M.F} {c : ℕ} (h : IsIntegerStep x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass2 - size2 (x.step (c - j))) =
      q * linearMomentDeficit x c - quadraticMomentDeficit x c := by
  have hz : ∀ j ∈ Finset.Ico (2 * c) q, ((q : ℝ) - j) * (M.mass2 - size2 (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [step_eq_top_of_le_neg_radius h (by linarith)]
    simp only [FiniteRankModel.mass2, sub_self, mul_zero]
  rw [sum_prefix_sums_eq_weighted_sum, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_step_codim_eq h, weighted_step_codim_sum_eq h]

end ConePoints
end AuxiliaryTheory.PrimeCoordinates
