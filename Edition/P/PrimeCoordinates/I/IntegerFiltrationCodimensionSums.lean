/- Reading edition
For IsIntegerStep x c and 2c <= q, evaluates triangular sums of step codimensions as
q * linearMomentDeficit x c - quadraticMomentDeficit x c by reordering prefix sums.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveFiltrationData

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectivePlane
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem sum_prefix_sums_eq_weighted_sum (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem sum_range_cast_eq_half_product (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_eq_top_of_le_neg_radius {x : M.F} {R : ℕ} (h : IsIntegerStep x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem sum_step_codim_eq {x : M.F} {c : ℕ} (h : IsIntegerStep x c) :
    ∑ j ∈ Finset.range (2 * c), (M.mass2 - relativeDimension (x.step (c - j))) = linearMomentDeficit x c := by
  rw [Finset.sum_sub_distrib, ← h.firstMoment_add_eq_step_sum, linearMomentDeficit]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem weighted_step_codim_sum_eq {x : M.F} {c : ℕ} (h : IsIntegerStep x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.mass2 - relativeDimension (x.step (c - j))) = quadraticMomentDeficit x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * relativeDimension (x.step (c - j)) =
      (2 * c - 1) * (x.firstMoment + c * M.mass2) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * relativeDimension (x.step (c - j)) := by
    rw [h.firstMoment_add_eq_step_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [quadraticMomentDeficit, h.norm_sq_eq_weighted_step_sum, e, sum_range_cast_eq_half_product]
  push_cast
  ring

theorem triangular_step_codim_sum_eq {x : M.F} {c : ℕ} (h : IsIntegerStep x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass2 - relativeDimension (x.step (c - j))) =
      q * linearMomentDeficit x c - quadraticMomentDeficit x c := by
  rw [sum_prefix_sums_eq_weighted_sum, ← sum_step_codim_eq h, ← weighted_step_codim_sum_eq h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [step_eq_top_of_le_neg_radius h (by linarith), FiniteRankModel.mass2, sub_self, mul_zero]

end ProjectivePlane
end AuxiliaryTheory.PrimeCoordinates
