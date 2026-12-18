/- Reading edition
Establishes the residue change of parameter formula for separating parameters, vanishing
for exact differentials, and equality of logarithmic residues with local orders cast into
the constant field.
Warning: in `derivativeResidue`, the last argument is the coefficient of the differential.
It is not a function whose derivative is taken.
-/

import P.ExplicitBounds.L.LocalResidueLinearityAndPowers

section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem residue_change_parameter {x t : F} (hx : isSeparatingParameter k x) (_ht : isSeparatingParameter k t) (P : Place2 k F)
    (h : F) : derivativeResidue k t P h = derivativeResidue k x P (h * dualDerivation k x t) := by
  unfold derivativeResidue
  rw [normalized_deriv_chain_rule (uniformizer_is_separating P) hx t]
  congr 1
  ring

private theorem residue_eq_uniformizer_residue {x : F} (hx : isSeparatingParameter k x) (P : Place2 k F) (h : F) :
    derivativeResidue k x P h = derivativeResidue k P.u P (h * dualDerivation k P.u x) :=
  residue_change_parameter (uniformizer_is_separating P) hx P h

private theorem uniformizer_residue_zero_of_integral (P : Place2 k F) {g : F} (hg : P.1 g ≤ 1) :
    derivativeResidue k P.u P g = 0 :=
  residue_zero_of_regular (uniformizer_is_separating P) P (by
    rw [deriv_self_of_separating (uniformizer_is_separating P), mul_one]
    exact hg)

private theorem residue_const_mul_zpow_eq_zero (P : Place2 k F) (a : k) {n : ℤ} (hn : n ≠ -1) :
    derivativeResidue k P.u P (algebraMap k F a * P.u ^ n) = 0 := by
  rw [residue_const_mul (uniformizer_is_separating P), residue_uniformizer_zpow]
  simp [hn]

private theorem residue_deriv_zero_of_pole_bound (P : Place2 k F) (n : ℕ) :
    ∀ f : F, P.1 (f * P.u ^ n) ≤ 1 → derivativeResidue k P.u P (dualDerivation k P.u f) = 0 := by
  have hsep := uniformizer_is_separating P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  induction n with
  | zero =>
    intro f hf
    rw [pow_zero, mul_one] at hf
    exact uniformizer_residue_zero_of_integral P (uniformizer_deriv_preserves_integral P hf)
  | succ n ih =>
    intro f hf
    set a := P.ev (f * P.u ^ (n + 1)) with ha
    set g := f - algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) with hg
    have hPowCancel : P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u) = 1 := by
      rw [← pow_succ, zpow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hu0)]
    have hgu : g * P.u ^ n * P.u = f * P.u ^ (n + 1) - algebraMap k F a := by
      calc g * P.u ^ n * P.u
          = f * (P.u ^ n * P.u) -
              algebraMap k F a * (P.u ^ (-((n : ℤ) + 1)) * (P.u ^ n * P.u)) := by
            rw [hg]
            ring
        _ = f * P.u ^ (n + 1) - algebraMap k F a := by rw [hPowCancel, ← pow_succ, mul_one]
    have hreg : P.1 (g * P.u ^ n) ≤ 1 := by
      rcases eq_or_ne (g * P.u ^ n) 0 with h0 | h0
      · rw [h0, map_zero]
        exact zero_le
      · have hlt : P.1 (g * P.u ^ n * P.u) < 1 := by
          rw [hgu]
          exact P.valuation_sub_ev_lt_one hf
        rw [← P.order_pos_iff_valuation_lt_one (mul_ne_zero h0 hu0), P.order_mul3 h0 hu0, P.uniformizer_spec.2.1] at hlt
        exact (P.order_nonneg_iff_valuation_le_one2 _).1 (by omega)
    have hfg : f = g + algebraMap k F a * P.u ^ (-((n : ℤ) + 1)) := by
      rw [hg, sub_add_cancel]
    have hd : dualDerivation k P.u (algebraMap k F a * P.u ^ (-((n : ℤ) + 1))) =
        algebraMap k F (a * ((-((n : ℤ) + 1) : ℤ) : k)) * P.u ^ (-((n : ℤ) + 1) - 1) := by
      rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow, deriv_self_of_separating hsep,
        smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [hfg, map_add, derivativeResidue_add hsep, ih g hreg, hd,
      residue_const_mul_zpow_eq_zero P _ (by omega), add_zero]

private theorem uniformizer_residue_deriv_zero (P : Place2 k F) (f : F) :
    derivativeResidue k P.u P (dualDerivation k P.u f) = 0 := by
  refine residue_deriv_zero_of_pole_bound P (-P.ord2 f).toNat f ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul, map_zero]
    exact zero_le
  · rw [← P.order_nonneg_iff_valuation_le_one2, P.order_mul3 hf (pow_ne_zero _ P.uniformizer_spec.2.2), ← zpow_natCast, P.order_zpow2,
      P.uniformizer_spec.2.1]
    omega

theorem residue_log_deriv_eq_order {x : F} (hx : isSeparatingParameter k x) (P : Place2 k F) {f : F} (hf : f ≠ 0) :
    derivativeResidue k x P (dualDerivation k x f / f) = (P.ord2 f : k) := by
  have hsep := uniformizer_is_separating P
  have hu0 : P.u ≠ 0 := P.uniformizer_spec.2.2
  set m := P.ord2 f with hm
  set w := f * P.u ^ (-m) with hw
  have hw0 : w ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hu0)
  have hwv : P.1 w = 1 := by
    rw [P.v_eq_sum_V hw0, hw, P.order_mul3 hf (zpow_ne_zero _ hu0), P.order_zpow2, P.uniformizer_spec.2.1]
    simp [hm]
  have hfw : f = P.u ^ m * w := by
    rw [hw, ← mul_assoc, mul_comm (P.u ^ m), mul_assoc, ← zpow_add₀ hu0, add_neg_cancel,
      zpow_zero, mul_one]
  have hLogDerivEq : dualDerivation k P.u f / f =
      dualDerivation k P.u w / w + algebraMap k F (m : k) * P.u ^ (-1 : ℤ) := by
    rw [hfw, Derivation.leibniz, Derivation.leibniz_zpow, deriv_self_of_separating hsep, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_one, zsmul_eq_mul, map_intCast, zpow_sub_one₀ hu0,
      zpow_neg_one]
    field_simp
  rw [residue_eq_uniformizer_residue hx, ← mul_div_right_comm, mul_comm,
    ← normalized_deriv_chain_rule hsep hx f, hLogDerivEq, derivativeResidue_add hsep, residue_const_mul hsep, residue_uniformizer_zpow,
    uniformizer_residue_zero_of_integral P ?_]
  · simp
  · rw [map_div₀, hwv, div_one]
    exact uniformizer_deriv_preserves_integral P hwv.le

theorem residue_deriv_eq_zero {x : F} (hx : isSeparatingParameter k x) (P : Place2 k F) (f : F) :
    derivativeResidue k x P (dualDerivation k x f) = 0 := by
  rw [residue_eq_uniformizer_residue hx, mul_comm, ← normalized_deriv_chain_rule (uniformizer_is_separating P) hx f]
  exact uniformizer_residue_deriv_zero P f

end ArithBounds.FunctionFields2
