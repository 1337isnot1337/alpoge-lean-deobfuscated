/- Reading edition
Shows integer casts have valuation at most one and proves the Witt null space descent
reduction using an integer polynomial product of shifted linear factors.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem valuation_intCast_le_one8 {k : Type} [Field k] (b : Valuation k ℝ≥0) (n : ℤ) : b n ≤ 1 := intCast_mem b.integer n

theorem witt_null_space_descent_holds : MomentBoundHypothesis := by
  intro k _ b ρ N i T γ hρ hγ h
  let π : Polynomial ℤ := ∏ m ∈ Finset.range i, (Polynomial.X - Polynomial.C ((N - i) / 2 + 1 + m))
  have hMonic : π.Monic := Polynomial.monic_prod_X_sub_C _ _
  have dg : π.natDegree = i := by simp only [π, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  have ev : ∀ l : ℤ, (l : k) ^ i = (π.eval l : ℤ) - ∑ j ∈ Finset.range i, (π.coeff j : k) * (l : k) ^ j := fun l => by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hMonic.coeff_natDegree, dg]
    push_cast
    ring
  simp only [ev, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine b.map_sub_le (b.map_sum_le fun l _ => ?_) (b.map_sum_le fun j hj => ?_)
  · by_cases hl : (N - l).natAbs + l.natAbs < i
    · have : π.eval l = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (i := (l - ((N - i) / 2 + 1)).toNat) (Finset.mem_range.2 (by omega)) ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        omega
      simp [this]
    · rw [map_mul]
      exact (mul_le_of_le_one_left' (valuation_intCast_le_one8 b _)).trans ((hγ l).trans (pow_le_pow_of_le_one zero_le hρ (by omega)))
  · rw [← Finset.mul_sum, map_mul]
    exact (mul_le_of_le_one_left' (valuation_intCast_le_one8 b _)).trans (h j (Finset.mem_range.1 hj))

end ArithmeticCore.ValuedFunctionFields.riemannRoch
