/- Reading edition
Basic facts about sections attaining the exact allowed pole order at a point, including
the order of nonzero quotients and the pole divisor of a ratio of two jointly exact
sections.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.NodalParameterChange
open coordinateData.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem not_mem_sub_point_iff_exact {D : Divisor3 k F} {P : Place2 k F} {x : F} (hx : x ∈ combinedStageValue D) :
    x ∉ combinedStageValue (D - point2 P) ↔ P.1 x = WithZero.exp (D P) := ⟨valuation_eq_of_mem_not_mem_sub_point hx, not_mem_sub_point_of_valuation_eq⟩

theorem order_eq_neg_of_val_eq_exp {P : Place2 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : P.ord2 x = -n := ord_eq_neg_of_valuation_eq_exp h

theorem ne_zero_of_val_eq_exp {P : Place2 k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : x ≠ 0 := by
  rintro rfl; simp only [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem order_div4 {P : Place2 k F} {x y : F} (x0 : x ≠ 0) (hyNe3 : y ≠ 0) : P.ord2 (y / x) = P.ord2 y - P.ord2 x := by
  rw [div_eq_mul_inv, P.order_mul3 hyNe3 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.order_zpow2]; ring

variable [IsAlgClosed k] [hasGraphSizeBound k F]

theorem ratio_pole_divisor_eq_add {D : Divisor3 k F} {x y : F} (hx : x ∈ combinedStageValue D) (hy : y ∈ combinedStageValue D) (x0 : x ≠ 0) (hyNe3 : y ≠ 0)
    (h : ∀ P, P.1 x = WithZero.exp (D P) ∨ P.1 y = WithZero.exp (D P)) :
    (principalDivisorOfFunction k (y / x))⁻ = principalDivisorOfFunction k x + D := by
  ext P
  have ex := (mem_riemann_roch_iff_neg_le_order x0).1 hx P
  have hYVal := (mem_riemann_roch_iff_neg_le_order hyNe3).1 hy P
  have e : P.ord2 (y / x) = P.ord2 y - P.ord2 x := by
    rw [div_eq_mul_inv, P.order_mul3 hyNe3 (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.order_zpow2]; ring
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.add_apply, principal_divisor_apply, principal_divisor_apply, e,
    Finsupp.zero_apply]
  rcases h P with h | h
  · rw [order_eq_neg_of_val_eq_exp h]; omega
  · rw [order_eq_neg_of_val_eq_exp h]; omega

end ArithmeticCore.Pipeline.NodalParameterChange
