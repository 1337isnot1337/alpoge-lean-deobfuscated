/- Reading edition
Expresses the unit-weight Witt index as the sum of slot degrees divided by pᵐ and deduces
a polynomial weight bound from its support.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace WeightBoundOfSlotDegreeSum

theorem sum_slot_degree_eq_sum_support {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : WittMultiIndex dep) :
    ∑ l, slotDegree p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem compatible_pairing_sum_formula {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : WittMultiIndex fun _ : ι => m + 1) : indexWeight p 1 b = ((∑ l, slotDegree p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_slot_degree_eq_sum_support]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end WeightBoundOfSlotDegreeSum

theorem weight_bound_of_slot_degree_sum : WeightBoundOfSlotDegreeSum := by
  intro p _ m K ι _ _ _ P d h
  rw [weightAtMost, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show indexWeight p 1 b ≤ d
  rw [WeightBoundOfSlotDegreeSum.compatible_pairing_sum_formula, div_le_iff₀ hp]
  exact_mod_cast h b hb

end ArithmeticCore.FixedDegree2
