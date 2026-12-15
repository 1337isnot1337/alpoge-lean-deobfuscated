/- Reading edition
Shows that the Witt weight with unit slot weights equals the sum of the slot degrees
divided by pᵐ.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace UnitWeightSlotDegreeFormula

private theorem sum_slot_degree_eq_weight2 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : WittMultiIndex dep) :
    ∑ l, slotDegree p b l = Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) b := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end UnitWeightSlotDegreeFormula

open UnitWeightSlotDegreeFormula in
theorem unit_weight_slot_degree_formula : UnitWeightSlotDegreeFormula := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sum_slot_degree_eq_weight2]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end ArithmeticCore.FixedDegree2
