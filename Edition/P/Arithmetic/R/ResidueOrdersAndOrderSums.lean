/- Reading edition
Defines an order on F via reduction after normalizing to norm one, proves it is well
defined, additive, scale invariant and locally constant, and develops additive finite sums
of place orders.
-/

import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L} {t : Ω}

variable (Ω) in
def ReductionData5.o (V : ReductionData5 F S) (i : S.ι) (P : Place5 L (S.K i)) (a : F) : ℤ :=
  P.order3 (V.red i (Classical.epsilon (fun c : Ω => V.v i (c • a) = 1) • a))

namespace IsReductionModel
variable {b : NormalizedPlace L t} {V : ReductionData5 F S} (h : IsReductionModel b.1 V) (hC : FunctionFieldInputs) (hR : MeanValueAxioms L t)
include h

include hR in
theorem exists_const_residue_mul {i : S.ι} {e : Ω} (he : b.1 e = 1) {a : F} (ha : V.v i a ≤ 1) :
    ∃ l : L, l ≠ 0 ∧ b.1 (e - algebraMap L Ω l) < 1 ∧ V.red i (e • a) = algebraMap L (S.K i) l * V.red i a := by
  obtain ⟨l, hl⟩ := hR.residue b e he.le
  refine ⟨l, ?_, hl, ?_⟩
  · rintro rfl
    simp [he] at hl
  · rw [Algebra.smul_def, h.addLe i _ _ ((h.ext i e).trans he).le ha, h.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 l) hl]

theorem exists_smul_valuation_eq_one {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) {a : F} (ha : a ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ V.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := hg a
  have h0 : b.1 c ≠ 0 := hc ▸ (map_ne_zero _).mpr ha
  exact ⟨c⁻¹, inv_ne_zero ((map_ne_zero _).mp h0), by rw [h.val_smul3, hc, map_inv₀, inv_mul_cancel₀ h0]⟩

include hC hR

theorem order_reduction_indep_of_scale {i : S.ι} (P : Place5 L (S.K i)) {a : F} {c c' : Ω} (hc : V.v i (c • a) = 1)
    (hc' : V.v i (c' • a) = 1) : P.order3 (V.red i (c • a)) = P.order3 (V.red i (c' • a)) := by
  have h0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  have e : c • a = (c / c') • c' • a := by rw [smul_smul, div_mul_cancel₀ _ h0]
  have he : b.1 (c / c') = 1 := by rwa [e, h.val_smul3, hc', mul_one] at hc
  obtain ⟨l, hl, -, hr⟩ := h.exists_const_residue_mul hR he hc'.le
  rw [e, hr, P.order_const_mul hC.existence3 hC.valZero hl]

theorem order_eq {i : S.ι} (P : Place5 L (S.K i)) {a : F} {c : Ω} (hc : V.v i (c • a) = 1) :
    V.o Ω i P a = P.order3 (V.red i (c • a)) :=
  h.order_reduction_indep_of_scale hC hR P (Classical.epsilon_spec (p := fun c : Ω => V.v i (c • a) = 1) ⟨c, hc⟩) hc

theorem localOrder_eq_of_norm_one {i : S.ι} (P : Place5 L (S.K i)) {a : F} (ha : V.v i a = 1) : V.o Ω i P a = P.order3 (V.red i a) := by
  simpa using h.order_eq hC hR P (c := 1) (by simpa using ha)

theorem localOrder_const {i : S.ι} (P : Place5 L (S.K i)) {e : Ω} (he : e ≠ 0) : V.o Ω i P (algebraMap Ω F e) = 0 := by
  have e1 : e⁻¹ • algebraMap Ω F e = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ he, map_one]
  rw [h.order_eq hC hR P (c := e⁻¹) (by rw [e1, map_one]), e1, h.red_one, P.order_one13 hC.existence3]

variable {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) (P : Place5 L (S.K i))
include hg

theorem localOrder_mul {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : V.o Ω i P (a * a') = V.o Ω i P a + V.o Ω i P a' := by
  obtain ⟨c, -, hc⟩ := h.exists_smul_valuation_eq_one hg ha
  obtain ⟨c', -, hc'⟩ := h.exists_smul_valuation_eq_one hg ha'
  have e : (c * c') • (a * a') = (c • a) * (c' • a') := by rw [smul_mul_smul_comm]
  rw [h.order_eq hC hR P (c := c * c') (by rw [e, map_mul, hc, hc', mul_one]), h.order_eq hC hR P hc, h.order_eq hC hR P hc', e,
    h.addLe i _ _ hc.le hc'.le,
    hC.existence3 _ _ P _ _ ((h.val_eq_one_iff_reduce_ne_zero hc.le).mp hc) ((h.val_eq_one_iff_reduce_ne_zero hc'.le).mp hc')]

theorem localOrder_inv {a : F} (ha : a ≠ 0) : V.o Ω i P a⁻¹ = -V.o Ω i P a := by
  have h1 := h.localOrder_mul hC hR hg P ha (inv_ne_zero ha)
  have h2 := h.localOrder_const hC hR P (one_ne_zero (α := Ω))
  rw [map_one] at h2
  rw [mul_inv_cancel₀ ha, h2] at h1
  omega

theorem localOrder_smul {e : Ω} (he : e ≠ 0) {a : F} (ha : a ≠ 0) : V.o Ω i P (e • a) = V.o Ω i P a := by
  rw [Algebra.smul_def, h.localOrder_mul hC hR hg P ((map_ne_zero _).mpr he) ha, h.localOrder_const hC hR P he, zero_add]

theorem localOrder_eq_of_close {a a' : F} (hlt : V.v i (a' - a) < V.v i a) : V.o Ω i P a' = V.o Ω i P a := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨c, hc0, hc⟩ := h.exists_smul_valuation_eq_one hg ha
  have h1 : V.v i (c • a' - c • a) < 1 := by
    rw [← smul_sub, ← hc, h.val_smul3, h.val_smul3]
    exact mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hc0))
  have h2 : V.v i (c • a') = 1 := by
    rw [← hc]
    exact Valuation.map_eq_of_sub_lt _ (hc ▸ h1)
  rw [h.order_eq hC hR P hc, h.order_eq hC hR P h2, (h.red_eq_red_iff h2.le hc.le).mpr h1]

end IsReductionModel

theorem IsPreModel.branch_order_eq_sum_endpoint_orders {b : NormalizedPlace L t} {M : GaussianRayAgreement Ω F S} (h : IsPreModel b.1 M) (hC : FunctionFieldInputs) (hR : MeanValueAxioms L t)
    (hg : ∀ i f, ∃ c, M.v i f = b.1 c) (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) : M.branchOrder β a =
      M.toReductionData5.o Ω β.1 β.2 a + if β ∈ S.nodeSupport2 then M.toReductionData5.o Ω (S.other4 β).1 (S.other4 β).2 a else 0 := by
  obtain ⟨c, -, hc⟩ := h.toIsReductionModel.exists_smul_valuation_eq_one (hg β.1) ha
  obtain ⟨c', -, hc'⟩ := h.toIsReductionModel.exists_smul_valuation_eq_one (hg (S.other4 β).1) ha
  rw [h.toIsReductionModel.order_eq hC hR _ hc, h.toIsReductionModel.order_eq hC hR _ hc']
  exact h.slope β a c c' hc hc'

def sumOrdersOn (p : Place5 Ω F → Prop) (a : F) : ℤ := ∑ᶠ (x) (_ : p x), x.order3 a

theorem orderSum_eq_finset_sum (p : Place5 Ω F → Prop) (a : F) (s : Finset (Place5 Ω F)) (hs : ∀ x, p x → x.order3 a ≠ 0 → x ∈ s) :
    sumOrdersOn p a = ∑ x ∈ s, if p x then x.order3 a else 0 := by
  have e : (fun x => ∑ᶠ (_ : p x), x.order3 a) = fun x => if p x then x.order3 a else 0 := funext fun x => finsum_eq_if
  unfold sumOrdersOn
  rw [e]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_cases hp : p x
  · exact hs x hp (by simpa [hp] using hx)
  · simp [hp] at hx

theorem orderSum_eq_zero {p : Place5 Ω F → Prop} {a : F} (h : ∀ x, p x → x.order3 a = 0) : sumOrdersOn p a = 0 := by
  rw [orderSum_eq_finset_sum p a ∅ fun x hp hx => (hx (h x hp)).elim, Finset.sum_empty]

theorem orderSum_mul [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) (p : Place5 Ω F → Prop) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    sumOrdersOn p (a * a') = sumOrdersOn p a + sumOrdersOn p a' := by
  let s := (hC.finiteSupport2 Ω F a ha).toFinset ∪ (hC.finiteSupport2 Ω F a' ha').toFinset
  have h1 : ∀ x, x.order3 a ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_left _ (by simpa using hx)
  have h2 : ∀ x, x.order3 a' ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_right _ (by simpa using hx)
  rw [orderSum_eq_finset_sum p a s fun x _ => h1 x, orderSum_eq_finset_sum p a' s fun x _ => h2 x, orderSum_eq_finset_sum p _ s fun x _ hx => ?_,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hC.existence3 _ _ x _ _ ha ha']
    split_ifs <;> simp
  · rw [hC.existence3 _ _ x _ _ ha ha'] at hx
    by_cases h0 : x.order3 a = 0
    · exact h2 x (by omega)
    · exact h1 x h0

theorem additive_vanishes_on_product (φ : F → ℤ) (hφ : ∀ a a', a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a') {e : Ω} (he : e ≠ 0)
    {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) (m : Ω →₀ ℤ) (h0 : φ (algebraMap Ω F e) = 0) (h1 : k = 0 ∨ φ x = 0)
    (h2 : φ u = 0) (h3 : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0 ∧ φ (x - algebraMap Ω F ξ) = 0) :
    φ (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u)) = 0 := by
  have one : φ 1 = 0 := by
    have := hφ 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  let A : Submonoid F :=
    { carrier := {a | a ≠ 0 ∧ φ a = 0}
      mul_mem' := fun ha ha' => ⟨mul_ne_zero ha.1 ha'.1, by rw [hφ _ _ ha.1 ha'.1, ha.2, ha'.2, add_zero]⟩
      one_mem' := ⟨one_ne_zero, one⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    intro a ha j
    have hi : a⁻¹ ∈ A := ⟨inv_ne_zero ha.1, by
      have := hφ a a⁻¹ ha.1 (inv_ne_zero ha.1)
      rw [mul_inv_cancel₀ ha.1, one, ha.2] at this
      omega⟩
    rcases j with j | j
    · simpa using A.pow_mem ha j
    · simpa [zpow_negSucc, inv_pow] using A.pow_mem hi (j + 1)
  have hk : x ^ k ∈ A := by
    rcases h1 with rfl | h1
    · simpa using A.one_mem
    · exact zp x ⟨hx, h1⟩ k
  rw [Algebra.smul_def]
  exact (A.mul_mem ⟨(map_ne_zero _).mpr he, h0⟩ (A.mul_mem (A.mul_mem hk
    (A.prod_mem fun ξ hξ => zp _ (h3 ξ hξ) _)) ⟨hu, h2⟩)).2

end ArithmeticCore.ValuedFunctionFields
