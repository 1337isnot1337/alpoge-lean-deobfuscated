/- Reading edition
Bounds the orders of translates of a simple field generator and establishes a summation
formula over places lying above each base place.
-/

module
public import P.AdditionalResults.R.ResidueTraceFormulaOverPlaces

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem adjoin_simple_generator_eq_top (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private theorem generator_sub_const_order_bounds {x : F} (hx : isSeparatingParameter k x) (c : k) (b : Place2 k k⟮x⟯) :
    letI := simple_subfield_is_function_field (k := k) hx;
    -1 ≤ b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ≤ 1 := by
  classical
  let := simple_subfield_is_function_field (k := k) hx
  obtain ⟨e, -, he⟩ := exists_equiv_places_of_generator (adjoin_simple_generator_eq_top (k := k) x)
  rw [← principal_divisor_apply, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

variable {x : F} (hx : isSeparatingParameter k x)
include hx

theorem place_sum_over_base_fiber (h : F) :
    letI := simple_subfield_is_function_field (k := k) hx
    haveI : Nonempty (Place2 k k⟮x⟯) := inferInstance
    ∀ b : Place2 k k⟮x⟯, ∑ᶠ (Q : Place2 k F) (_ : (simpleSubfieldInclusion x).upper_companion Q = b), localBallFamily k x Q h =
      localBallFamily k (IntermediateField.AdjoinSimple.gen k x) b (Algebra.trace k⟮x⟯ F h) := by
  let := simple_subfield_is_function_field (k := k) hx
  intro b
  have hg := adjoin_simple_gen_is_separating hx
  set ξ := AdjoinSimple.gen k x with hXiDef
  have hXiCast : (ξ : F) = x := AdjoinSimple.coe_gen k x
  have hXiNeZero : ξ ≠ 0 := fun e => hx.1 (by
    rw [← hXiCast, e, ZeroMemClass.coe_zero]
    exact isAlgebraic_zero)
  rcases le_or_gt (b.1 ξ) 1 with hle | hlt
  ·
    set w := ξ - algebraMap k k⟮x⟯ (b.ev ξ) with hw
    have hWNeZero : w ≠ 0 := fun e => hg.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    have hb1 : b.ord2 w = 1 :=
      le_antisymm (generator_sub_const_order_bounds hx _ b).2 ((b.order_pos_iff_valuation_lt_one hWNeZero).2 (b.valuation_sub_ev_lt_one hle))
    have hwK : isSeparatingParameter k w := (separating_iff_deriv_ne_zero hg).2 (by
      rw [hw, map_sub, deriv_self_of_separating hg, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have hWCast : (w : F) = x - algebraMap k F (b.ev ξ) := by
      rw [hw, AddSubgroupClass.coe_sub, hXiCast]
      rfl
    have hWProperty : isSeparatingParameter k (w : F) := (separating_iff_deriv_ne_zero hx).2 (by
      rw [hWCast, map_sub, deriv_self_of_separating hx, Derivation.map_algebraMap, sub_zero]
      exact one_ne_zero)
    have hDerivXi : derivWithRespectTo k w ξ = 1 := by
      rw [← deriv_self_of_separating hwK, hw, map_sub (derivWithRespectTo k (ξ - _)) ξ, Derivation.map_algebraMap, sub_zero]
    have hDerivX2 : derivWithRespectTo k (w : F) x = 1 := by
      rw [← deriv_self_of_separating hWProperty, hWCast, map_sub (derivWithRespectTo k (x - _)) x, Derivation.map_algebraMap,
        sub_zero]
    rw [residue_change_parameter hwK hg, hDerivXi, mul_one,
      ← sum_residues_eq_residue_trace hx w hwK hWProperty b hb1 h]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [residue_change_parameter hWProperty hx, hDerivX2, mul_one]
  ·
    have hi : isSeparatingParameter k ξ⁻¹ := (separating_iff_deriv_ne_zero hg).2 (by
      rw [Derivation.leibniz_inv, deriv_self_of_separating hg, smul_eq_mul, mul_one, neg_ne_zero]
      exact pow_ne_zero _ (inv_ne_zero hXiNeZero))
    have hx0 : x ≠ 0 := fun e => hXiNeZero (Subtype.ext (hXiCast.trans e))
    have hXiInvProperty : isSeparatingParameter k (ξ⁻¹ : k⟮x⟯).1 := by
      rw [IntermediateField.coe_inv, hXiCast]
      exact (separating_iff_deriv_ne_zero hx).2 (by
        rw [Derivation.leibniz_inv, deriv_self_of_separating hx, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0))
    have hDerivXi : derivWithRespectTo k ξ⁻¹ ξ = -ξ ^ 2 := by
      have e := (derivWithRespectTo k ξ⁻¹).leibniz_inv ξ
      rw [deriv_self_of_separating hi, smul_eq_mul] at e
      have e' : ξ⁻¹ ^ 2 * derivWithRespectTo k ξ⁻¹ ξ = -1 := by linear_combination e
      rw [← one_mul (derivWithRespectTo k ξ⁻¹ ξ), ← one_pow 2, ← mul_inv_cancel₀ hXiNeZero, mul_pow, mul_assoc, e',
        mul_neg_one]
    have hDerivX2 : derivWithRespectTo k (ξ⁻¹ : k⟮x⟯).1 x = -x ^ 2 := by
      have e := (derivWithRespectTo k (ξ⁻¹ : k⟮x⟯).1).leibniz_inv x
      rw [show x⁻¹ = (ξ⁻¹ : k⟮x⟯).1 by rw [IntermediateField.coe_inv, hXiCast], deriv_self_of_separating hXiInvProperty,
        smul_eq_mul] at e
      have e' : (ξ⁻¹ : k⟮x⟯).1 ^ 2 * derivWithRespectTo k (ξ⁻¹ : k⟮x⟯).1 x = -1 := by linear_combination e
      rw [IntermediateField.coe_inv, hXiCast] at e'
      rw [← one_mul (derivWithRespectTo k (ξ⁻¹ : k⟮x⟯).1 x), ← one_pow 2, ← mul_inv_cancel₀ hx0, mul_pow,
        mul_assoc, IntermediateField.coe_inv, hXiCast, e', mul_neg_one]
    have hXiOrderNeg : b.ord2 ξ < 0 := lt_of_not_ge fun h0 => (not_le.2 hlt) ((b.order_nonneg_iff_valuation_le_one2 ξ).1 h0)
    have hXiOrderEqNegOne : b.ord2 ξ = -1 := by
      have := (generator_sub_const_order_bounds hx 0 b).1
      rw [map_zero, sub_zero, ← hXiDef] at this
      omega
    have hb1 : b.ord2 ξ⁻¹ = 1 := by
      rw [← zpow_neg_one, Place2.order_zpow2, hXiOrderEqNegOne]
      norm_num
    have key := sum_residues_eq_residue_trace hx ξ⁻¹ hi hXiInvProperty b hb1 (h * -x ^ 2)
    rw [residue_change_parameter hi hg, hDerivXi]
    have hTraceMulNegSq : Algebra.trace k⟮x⟯ F (h * -x ^ 2) = Algebra.trace k⟮x⟯ F h * -ξ ^ 2 := by
      rw [show h * -x ^ 2 = (-ξ ^ 2) • h by
          rw [Algebra.smul_def, map_neg, map_pow, AdjoinSimple.algebraMap_gen, mul_comm],
        map_smul, smul_eq_mul, mul_comm]
    rw [← hTraceMulNegSq, ← key]
    refine finsum_congr fun Q => finsum_congr fun _ => ?_
    rw [residue_change_parameter hXiInvProperty hx, hDerivX2]

end FunctionFields
