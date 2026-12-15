/- Reading edition
Develops closure properties of a vanishing predicate at a nodal branch, showing it is
stable under sum, difference and integral multiplication, and characterising when
constants and shifted functions vanish via the base valuation.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : NodalConfiguration L} {V : ReductionData5 F S} {β : S.ComponentPlace}

theorem vanishes_of_val_lt_one (hV : IsReductionModel b V) {a : F} (h : V.v β.1 a < 1) : V.Vanishes β a :=
  ⟨h.le, Or.inl ((hV.regularMem _ _ h.le).2 h)⟩

theorem weighted_of_vanishes {a : F} (h : V.Vanishes β a) : V.IsRegular3 a β := β.2.bounded_mono232 (by norm_num) h.2

theorem vanishes_iff_bounded_regular_eval_zero (hC : FunctionFieldInputs) {a : F} : V.Vanishes β a ↔ V.v β.1 a ≤ 1 ∧ V.IsRegular3 a β ∧ V.ev β a = 0 :=
  ⟨fun h => ⟨h.1, weighted_of_vanishes h, (β.2.val_eq_zero_iff hC (weighted_of_vanishes h)).2 h.2⟩,
    fun h => ⟨h.1, (β.2.val_eq_zero_iff hC h.2.1).1 h.2.2⟩⟩

theorem vanishes_add (hC : FunctionFieldInputs) (hV : IsReductionModel b V) {a a' : F} (h : V.Vanishes β a) (h' : V.Vanishes β a') :
    V.Vanishes β (a + a') :=
  ⟨hV.val_add_le_one2 h.1 h'.1, by rw [hV.mulLe _ _ _ h.1 h'.1]; exact hC.dualSpan _ _ _ _ _ _ h.2 h'.2⟩

theorem vanishes_sub (hC : FunctionFieldInputs) (hV : IsReductionModel b V) {a a' : F} (h : V.Vanishes β a) (h' : V.Vanishes β a') :
    V.Vanishes β (a - a') :=
  ⟨hV.val_sub_le_one2 h.1 h'.1, by rw [hV.red_sub h.1 h'.1]; exact β.2.bounded_sub8 hC.existence3 hC.dualSpan h.2 h'.2⟩

theorem vanishes_mul_integral (hC : FunctionFieldInputs) (hV : IsReductionModel b V) {a a' : F} (h : V.Vanishes β a) (h1 : V.v β.1 a' ≤ 1)
    (h2 : V.IsRegular3 a' β) : V.Vanishes β (a * a') :=
  ⟨hV.val_mul_le_one2 h.1 h1, by rw [hV.addLe _ _ _ h.1 h1]; simpa using β.2.bounded_mul67 hC.existence3 h.2 h2⟩

theorem const_integral_and_weighted (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {c : Ω} (hc : b c ≤ 1) :
    V.v β.1 (algebraMap Ω F c) ≤ 1 ∧ V.IsRegular3 (algebraMap Ω F c) β := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  refine ⟨by rwa [hV.ext], ?_⟩
  unfold ReductionData5.IsRegular3
  rw [hV.reduce_algebraMap_of_close (hb.algebra_map_le_one l) hl]
  exact β.2.ordGe_zero_algebraMap hC.valZero l

theorem bounded_regular_add (hC : FunctionFieldInputs) (hV : IsReductionModel b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.IsRegular3 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.IsRegular3 a' β) : V.v β.1 (a + a') ≤ 1 ∧ V.IsRegular3 (a + a') β :=
  ⟨hV.val_add_le_one2 h.1 h'.1, by
    unfold ReductionData5.IsRegular3; rw [hV.mulLe _ _ _ h.1 h'.1]; exact hC.dualSpan _ _ _ _ _ _ h.2 h'.2⟩

theorem bounded_regular_mul (hC : FunctionFieldInputs) (hV : IsReductionModel b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.IsRegular3 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.IsRegular3 a' β) : V.v β.1 (a * a') ≤ 1 ∧ V.IsRegular3 (a * a') β :=
  ⟨hV.val_mul_le_one2 h.1 h'.1, by
    unfold ReductionData5.IsRegular3; rw [hV.addLe _ _ _ h.1 h'.1]; simpa using β.2.bounded_mul67 hC.existence3 h.2 h'.2⟩

theorem vanishes_algebraMap_iff (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {c : Ω} :
    V.Vanishes β (algebraMap Ω F c) ↔ b c < 1 := by
  refine ⟨fun h => ?_, fun h => vanishes_of_val_lt_one hV (by rwa [hV.ext])⟩
  obtain ⟨l, hl⟩ := hb.residue c (by simpa [hV.ext] using h.1)
  have h2 := h.2
  rw [hV.reduce_algebraMap_of_close (hb.algebra_map_le_one l) hl] at h2
  simpa [β.2.eq_zero_of_const_upperTail_one hC.valZero h2] using hl

theorem not_vanishes_one (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) : ¬V.Vanishes β 1 := by
  simpa using (vanishes_algebraMap_iff (β := β) (c := 1) hC hb hV).not

theorem unit_of_bounded_regular_not_vanishing (hC : FunctionFieldInputs) (hV : IsReductionModel b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.IsRegular3 a β) (h' : ¬V.Vanishes β a) :
    a ≠ 0 ∧ V.v β.1 a = 1 ∧ V.v β.1 a⁻¹ ≤ 1 ∧ V.IsRegular3 a⁻¹ β := by
  have h1 : V.v β.1 a = 1 := le_antisymm h.1 (not_lt.1 fun hh => h' (vanishes_of_val_lt_one hV hh))
  have h0 : V.red β.1 a ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero h.1).1 h1
  refine ⟨by rintro rfl; simp at h1, h1, by simp [h1], ?_⟩
  unfold ReductionData5.IsRegular3
  rw [hV.red_inv h1]
  refine β.2.inv_upperTail_zero hC h0 ?_
  have h2 := (β.2.upperTail_iff_of_ne_zero h0).1 h.2
  have h3 : ¬(1 ≤ β.2.order3 (V.red β.1 a)) := fun hh => h' ⟨h.1, Or.inr hh⟩
  omega

theorem vanishes_inv_of_not_weighted (hC : FunctionFieldInputs) (hV : IsReductionModel b V) {a : F} (h : V.v β.1 a = 1) (h' : ¬V.IsRegular3 a β) : V.Vanishes β a⁻¹ := by
  have h0 : V.red β.1 a ≠ 0 := (hV.val_eq_one_iff_reduce_ne_zero h.le).1 h
  refine ⟨by simp [h], Or.inr ?_⟩
  rw [hV.red_inv h, β.2.valuation_order_inv hC.existence3 h0]
  have : ¬(0 ≤ β.2.order3 (V.red β.1 a)) := fun hh => h' (Or.inr hh)
  omega

theorem vanishes_sub_constantLift_eval (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.IsRegular3 a β) :
    V.Vanishes β (a - mapConstant Ω (V.ev β a)) := by
  have h1 : V.v β.1 (mapConstant Ω (V.ev β a) : F) ≤ 1 := by rw [hV.ext]; exact hb.algebra_map_le_one _
  refine ⟨hV.val_sub_le_one2 h.1 h1, ?_⟩
  rw [hV.red_sub h.1 h1, hV.chartRegular]
  exact β.2.sub_val_upperTail_one hC h.2

theorem vanishes_sub_const_iff (hC : FunctionFieldInputs) (hb : IsResidueSetting L b) (hV : IsReductionModel b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.IsRegular3 a β)
    (c : Ω) : V.Vanishes β (a - algebraMap Ω F c) ↔ b (c - algebraMap L Ω (V.ev β a)) < 1 := by
  rw [← vanishes_algebraMap_iff (β := β) hC hb hV, map_sub]
  have h1 := vanishes_sub_constantLift_eval hC hb hV h
  exact ⟨fun h2 => by simpa using vanishes_sub hC hV h1 h2, fun h2 => by simpa using vanishes_sub hC hV h1 h2⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
