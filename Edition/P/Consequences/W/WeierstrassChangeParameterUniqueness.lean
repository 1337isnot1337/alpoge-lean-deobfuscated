/- Reading edition
Shows that two variable changes between the same Weierstrass curves have equal squared
scaling factors and equal x-translations when c4 and c6 are nonzero in characteristic
zero.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

theorem variable_change_sq_u_and_r_eq {K : Type} [Field K] [CharZero K] {V W : WeierstrassCurve K}
    (hc₄ : V.c₄ ≠ 0) (hcSixNe : V.c₆ ≠ 0) {C C' : WeierstrassCurve.VariableChange K} (h : C • V = W)
    (h' : C' • V = W) : (C'.u : K) ^ 2 = (C.u : K) ^ 2 ∧ C'.r = C.r := by
  have hSmulEq : C • V = C' • V := h.trans h'.symm
  have h4 := congrArg WeierstrassCurve.c₄ hSmulEq
  have hCSixEq := congrArg WeierstrassCurve.c₆ hSmulEq
  have h2 := congrArg WeierstrassCurve.b₂ hSmulEq
  simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆,
    WeierstrassCurve.variableChange_b₂, Units.val_inv_eq_inv_val] at h4 hCSixEq h2
  have hx0 : ((C.u : K)⁻¹) ≠ 0 := inv_ne_zero C.u.ne_zero
  have hy0 : ((C'.u : K)⁻¹) ≠ 0 := inv_ne_zero C'.u.ne_zero
  have hInvFourthEq : ((C.u : K)⁻¹) ^ 4 = ((C'.u : K)⁻¹) ^ 4 := mul_right_cancel₀ hc₄ h4
  have hInvSixthEq : ((C.u : K)⁻¹) ^ 6 = ((C'.u : K)⁻¹) ^ 6 := mul_right_cancel₀ hcSixNe hCSixEq
  have e2 : ((C.u : K)⁻¹) ^ 2 = ((C'.u : K)⁻¹) ^ 2 := by
    refine mul_right_cancel₀ (pow_ne_zero 4 hx0) ?_
    calc ((C.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 = ((C.u : K)⁻¹) ^ 6 := by ring
      _ = ((C'.u : K)⁻¹) ^ 6 := hInvSixthEq
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C'.u : K)⁻¹) ^ 4 := by ring
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 := by rw [hInvFourthEq]
  refine ⟨?_, ?_⟩
  · rw [inv_pow, inv_pow, _root_.inv_inj] at e2
    exact e2.symm
  · rw [e2] at h2
    have hb := mul_left_cancel₀ (pow_ne_zero 2 hy0) h2
    have h12 : (12 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h12 (by linear_combination -hb)

end ArithmeticResults.DegreeTheory
