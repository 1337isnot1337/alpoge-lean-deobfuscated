/- Reading edition
Provides finite sum manipulation lemmas, order finiteness at places, residue facts for
residue settings, supremum valuation bounds, the branch equivalence relation, and the
local chart subring.
-/

import P.Arithmetic.N.NodalReductionStatementCatalog
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open scoped NNReal Classical

theorem finsum_cond_eq_finset_sum_filter {α : Type} (C : α → Prop) (φ : α → ℤ) (s : Finset α) (hs : ∀ x, C x → φ x ≠ 0 → x ∈ s) :
    ∑ᶠ (x) (_ : C x), φ x = ∑ x ∈ s with C x, φ x := by
  refine finsum_cond_eq_sum_of_cond_iff φ fun {x} hx => ?_
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨hs x h hx, h⟩, fun h => h.2⟩

theorem finsum_cond_congr_of_support {α : Type} {C C' : α → Prop} {φ ψ : α → ℤ} (h : ∀ x, φ x ≠ 0 ∨ ψ x ≠ 0 → (C x ↔ C' x))
    (h' : ∀ x, C x → C' x → φ x = ψ x) : ∑ᶠ (x) (_ : C x), φ x = ∑ᶠ (x) (_ : C' x), ψ x := by
  refine finsum_congr fun x => ?_
  by_cases h1 : C x <;> by_cases h2 : C' x
  · simp [h1, h2, h' x h1 h2]
  · have : φ x = 0 := by by_contra h0; exact h2 ((h x (Or.inl h0)).1 h1)
    simp [h2, this]
  · have : ψ x = 0 := by by_contra h0; exact h1 ((h x (Or.inr h0)).2 h2)
    simp [h1, this]
  · simp [h1, h2]

theorem finsum_cond_add {α : Type} (C : α → Prop) {φ ψ : α → ℤ} (h : {x | C x ∧ φ x ≠ 0}.Finite)
    (h' : {x | C x ∧ ψ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x), (φ x + ψ x) = ∑ᶠ (x) (_ : C x), φ x + ∑ᶠ (x) (_ : C x), ψ x :=
  finsum_mem_add_distrib' (s := {x | C x}) h h'

section Count
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : FunctionFieldInputs) (C : Place5 k F → Prop)
include hC

theorem finite_setOf_order_ne_zero {a : F} (ha : a ≠ 0) : {x | C x ∧ x.order3 a ≠ 0}.Finite :=
  (hC.finiteSupport2 k F a ha).subset fun _ h => h.2

theorem order_sum_mul {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ᶠ (x) (_ : C x), x.order3 (a * a') = ∑ᶠ (x) (_ : C x), x.order3 a + ∑ᶠ (x) (_ : C x), x.order3 a' := by
  rw [← finsum_cond_add C (finite_setOf_order_ne_zero hC C ha) (finite_setOf_order_ne_zero hC C ha')]
  simp only [hC.existence3 k F _ a a' ha ha']

theorem localOrder_algebraMap {c : k} (hc : c ≠ 0) : ∑ᶠ (x) (_ : C x), x.order3 (algebraMap k F c) = 0 := by
  simp [hC.valZero k F _ c hc]

theorem order_le_localOrder {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.OrderAtLeast3 0 a) {y : Place5 k F} (hy : C y) :
    y.order3 a ≤ ∑ᶠ (x) (_ : C x), x.order3 a := by
  rw [finsum_cond_eq_finset_sum_filter C _ (insert y (finite_setOf_order_ne_zero hC C ha).toFinset) fun x h1 h2 => by simp [h1, h2]]
  refine Finset.single_le_sum (f := fun x : Place5 k F => x.order3 a) (fun x hx => ?_) (by simp [hy])
  exact (x.upperTail_iff_of_ne_zero ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem localOrder_nonneg {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.OrderAtLeast3 0 a) : 0 ≤ ∑ᶠ (x) (_ : C x), x.order3 a := by
  rw [finsum_cond_eq_finset_sum_filter C _ (finite_setOf_order_ne_zero hC C ha).toFinset fun x h1 h2 => by simp [h1, h2]]
  exact Finset.sum_nonneg fun x hx => (x.upperTail_iff_of_ne_zero ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem exists_pole_of_nonconstant {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : ∃ x : Place5 k F, ¬x.OrderAtLeast3 0 a := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hC.liftBound2 k F a h
  exact ha c hc

omit hC in
theorem transcendental_of_ne_const2 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : Transcendental k a := by
  intro h
  have := IsCurveFunctionField.isAlgClosed2 (k := k) (F := F)
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 h1
  exact ha c hc.symm

end Count

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem _root_.ArithmeticCore.ValuedFunctionFields.IsResidueSetting.algebra_map_le_one (h : IsResidueSetting L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (h.const l hl).le

theorem _root_.ArithmeticCore.ValuedFunctionFields.IsResidueSetting.le_one_of_sub_algebra_map_lt_one (h : IsResidueSetting L b) {c : Ω} {l : L} (hc : b (c - algebraMap L Ω l) < 1) :
    b c ≤ 1 := by
  simpa using b.map_add_le hc.le (h.algebra_map_le_one l)

theorem _root_.ArithmeticCore.ValuedFunctionFields.IsResidueSetting.eq_of_sub_algebra_map_lt_one (h : IsResidueSetting L b) {c : Ω} {l l' : L}
    (hc : b (c - algebraMap L Ω l) < 1) (hc' : b (c - algebraMap L Ω l') < 1) : l = l' := by
  by_contra hNonzero
  have := b.map_sub_lt hc' hc
  rw [sub_sub_sub_cancel_left, ← map_sub, h.const _ (sub_ne_zero.2 hNonzero)] at this
  exact lt_irrefl _ this

theorem _root_.ArithmeticCore.ValuedFunctionFields.IsResidueSetting.val_eq_one_iff_residue_ne_zero (h : IsResidueSetting L b) {c : Ω} {l : L}
    (hc : b (c - algebraMap L Ω l) < 1) : b c = 1 ↔ l ≠ 0 := by
  constructor
  · rintro h1 rfl
    simp [h1] at hc
  · intro hl
    have := b.map_add_eq_of_lt_right (x := c - algebraMap L Ω l) (y := algebraMap L Ω l) (by rwa [h.const l hl])
    simpa [h.const l hl] using this

theorem _root_.ArithmeticCore.ValuedFunctionFields.IsResidueSetting.infinite_base (h : IsResidueSetting L b) : Infinite L := by
  have := h.char
  infer_instance

theorem supValuation_le_iff {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} :
    supValuation3 v a ≤ s ↔ ∀ i, v i a ≤ s := by simp [supValuation3]

theorem le_supValuation2 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) (i : ι) : v i a ≤ supValuation3 v a :=
  supValuation_le_iff.1 le_rfl i

theorem supValuation_lt_iff {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} (hs : 0 < s) :
    supValuation3 v a < s ↔ ∀ i, v i a < s := by simp [supValuation3, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < s from hs)]

variable {S : NodalConfiguration L} (V : ReductionData5 F S)

theorem loc_partner_eq (β : S.ComponentPlace) (C : Place5 Ω F → Prop) : V.Loc (S.other4 β) C = V.Loc β C := by
  ext a
  simp only [ReductionData5.Loc, Set.mem_setOf_eq, S.mapEq β]
  tauto

theorem branch_rel_refl {f : F} {β : S.ComponentPlace} (h : V.IsRegular3 f β) : V.Auxiliary3 Ω f β β := ⟨h, h, fun _ _ => rfl⟩

variable {V} in
theorem branch_rel_symm {f : F} {β β' : S.ComponentPlace} (h : V.Auxiliary3 Ω f β β') : V.Auxiliary3 Ω f β' β :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩

variable {V} in
theorem branch_rel_trans {f : F} {β β' β'' : S.ComponentPlace} (h : V.Auxiliary3 Ω f β β') (h' : V.Auxiliary3 Ω f β' β'') :
    V.Auxiliary3 Ω f β β'' := ⟨h.1, h'.2.1, fun a ha => (h.2.2 a ha).trans (h'.2.2 a ha)⟩

def locSubring [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (β : S.ComponentPlace) (C : Place5 Ω F → Prop) : Subring F where
  carrier := V.Loc β C
  mul_mem' ha hb := ⟨fun x hx => by simpa using x.bounded_mul67 hC.existence3 (ha.1 x hx) (hb.1 x hx),
    by rw [map_mul]; exact mul_le_one' ha.2.1 hb.2.1, by rw [map_mul]; exact mul_le_one' ha.2.2 hb.2.2⟩
  one_mem' := ⟨fun x _ => by simpa using x.ordGe_zero_algebraMap hC.valZero 1, by simp, by simp⟩
  add_mem' ha hb := ⟨fun x hx => hC.dualSpan _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
    Valuation.map_add_le _ ha.2.1 hb.2.1, Valuation.map_add_le _ ha.2.2 hb.2.2⟩
  zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp, by simp⟩
  neg_mem' ha := ⟨fun x hx => x.bounded_neg7 hC.existence3 (ha.1 x hx), by simpa using ha.2.1, by simpa using ha.2.2⟩

theorem algebra_map_mem_loc_of_le_one [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (hV : IsReductionModel b V) (β : S.ComponentPlace) (C : Place5 Ω F → Prop) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ V.Loc β C :=
  ⟨fun x _ => x.ordGe_zero_algebraMap hC.valZero c, by rwa [hV.ext], by rwa [hV.ext]⟩

variable {V} in
theorem ev_eq_partner_of_germ (hb : IsResidueSetting L b) {β : S.ComponentPlace} {C : Place5 Ω F → Prop} (h : V.Germ b β C)
    (h' : V.Germ b (S.other4 β) C) {a : F} (ha : a ∈ V.Loc β C) : V.ev β a = V.ev (S.other4 β) a := by
  obtain ⟨x, hx⟩ := h.exists_gauss_norm_eq_weighted_coeff
  exact hb.eq_of_sub_algebra_map_lt_one ((h.value a ha).2 x hx) ((h'.value a (by rwa [loc_partner_eq])).2 x hx)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
