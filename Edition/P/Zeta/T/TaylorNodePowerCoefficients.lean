/- Reading edition
Studies Taylor coefficients at a node of X powers times node polynomial powers, showing
low coefficients vanish, diagonal ones are nonzero products of node gaps, and higher ones
satisfy convolution identities.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.TaylorNodeCoefficients

open Polynomial ZetaTheory.Probabilistic.NodeDegreeBounds

variable {k : ℕ} (node : Fin k → ℤ)

def nodePowerTaylorCoeff (m : ℕ) (v : Fin k) (j i : ℕ) : ℤ :=
  (taylor (node v) (X ^ i * nodePoly2 node ^ j)).coeff m

def componentInterval (s p : ℕ) (v : Fin k) : ℤ :=
  (taylor (node v) (nodePoly2 node ^ s)).coeff p

theorem nodePoly_eq_mul_cofactor (v : Fin k) : nodePoly2 node = (X - C (node v)) * nodePolyExcept node v := by
  unfold nodePoly2 nodePolyExcept
  exact (Finset.mul_prod_erase Finset.univ (fun w => X - C (node w)) (Finset.mem_univ v)).symm

theorem taylor_nodePoly_pow_eq (v : Fin k) (s : ℕ) :
    taylor (node v) (nodePoly2 node ^ s) = X ^ s * taylor (node v) (nodePolyExcept node v) ^ s := by
  rw [taylor_pow, nodePoly_eq_mul_cofactor node v, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    mul_pow]

theorem taylorCoeff_eq_zero_of_lt {m j : ℕ} (v : Fin k) (i : ℕ) (h : m < j) : nodePowerTaylorCoeff node m v j i = 0 := by
  unfold nodePowerTaylorCoeff
  rw [taylor_mul, taylor_nodePoly_pow_eq, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]

theorem nodePowCoeff_eq_zero_of_lt {s p : ℕ} (v : Fin k) (h : p < s) : componentInterval node s p v = 0 := by
  unfold componentInterval
  rw [taylor_nodePoly_pow_eq, coeff_X_pow_mul', if_neg (by omega)]

theorem nodePowCoeff_diag_eq (v : Fin k) (s : ℕ) :
    componentInterval node s s v = (∏ w ∈ Finset.univ.erase v, (node v - node w)) ^ s := by
  unfold componentInterval
  rw [taylor_nodePoly_pow_eq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← taylor_pow,
    taylor_coeff_zero, eval_pow]
  congr 1
  simp [nodePolyExcept, eval_prod]

theorem nodePowCoeff_diag_ne_zero (hinj : Function.Injective node) (v : Fin k) (s : ℕ) :
    componentInterval node s s v ≠ 0 := by
  rw [nodePowCoeff_diag_eq]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_)
  exact (Finset.ne_of_mem_erase hw) (hinj h).symm

theorem taylorCoeff_add_eq_conv (v : Fin k) (m j i s : ℕ) :
    nodePowerTaylorCoeff node m v (j + s) i =
      ∑ p ∈ Finset.range (m + 1), componentInterval node s p v * nodePowerTaylorCoeff node (m - p) v j i := by
  unfold nodePowerTaylorCoeff componentInterval
  rw [show (X ^ i * nodePoly2 node ^ (j + s) : ℤ[X]) = nodePoly2 node ^ s * (X ^ i * nodePoly2 node ^ j) by ring,
    taylor_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem taylorCoeff_shift_eq_conv (v : Fin k) (m j i s : ℕ) :
    nodePowerTaylorCoeff node (m + s) v (j + s) i =
      ∑ q ∈ Finset.range (m + 1), componentInterval node s (s + q) v * nodePowerTaylorCoeff node (m - q) v j i := by
  rw [taylorCoeff_add_eq_conv, show m + s + 1 = s + (m + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun p hp => by rw [nodePowCoeff_eq_zero_of_lt node v (Finset.mem_range.mp hp), zero_mul]),
    zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show m + s - (s + q) = m - q by omega]

end ZetaTheory.Probabilistic.NodeDegreeBounds.TaylorNodeCoefficients
