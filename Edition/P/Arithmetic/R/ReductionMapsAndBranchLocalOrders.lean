/- Reading edition
Develops reduction maps for valuations bounded by one, negative-log valuation lemmas,
involutive branch swaps, subrings of functions regular over a branch, residue value
arithmetic, and summed local orders over places lying over a branch.
-/

import P.Arithmetic.S.SemistableModelAxiomPackage
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem neg_log_zpow (a : ℝ≥0) (n : ℤ) : size2 (a ^ n) = n * size2 a := by
  unfold size2
  rw [NNReal.coe_zpow, Real.log_zpow]
  ring

theorem negLog_le_iff {a a' : ℝ≥0} (ha : a ≠ 0) (ha' : a' ≠ 0) : size2 a ≤ size2 a' ↔ a' ≤ a := by
  unfold size2
  rw [neg_le_neg_iff, Real.log_le_log_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha'))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_le_coe

theorem negLog_pos_iff {a : ℝ≥0} (ha : a ≠ 0) : 0 < size2 a ↔ a < 1 := by
  unfold size2
  rw [neg_pos, Real.log_neg_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_lt_one

theorem ne_zero_lt_one_of_negLog_eq_one {a : ℝ≥0} (h : size2 a = 1) : a ≠ 0 ∧ a < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [size2] at h
  exact ⟨ha, (negLog_pos_iff ha).mp (by rw [h]; exact one_pos)⟩

section ReductionData5

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : NodalConfiguration L} {M : ReductionData5 F S}

namespace IsReductionModel
variable (h : IsReductionModel b M)
include h

theorem reduce_zero5 (i : S.ι) : M.red i 0 = 0 :=
  (h.regularMem i 0 (by simp)).mpr (by simp)

theorem red_one (i : S.ι) : M.red i 1 = 1 := by
  simpa using h.chartRegular i 1

theorem reduce_neg2 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.red i (-f) = -M.red i f := by
  have h1 := h.mulLe i f (-f) hf (by rwa [Valuation.map_neg])
  rw [add_neg_cancel, h.reduce_zero5 i] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem red_sub {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i (f - f') = M.red i f - M.red i f' := by
  rw [sub_eq_add_neg, h.mulLe i f (-f') hf (by rwa [Valuation.map_neg]), h.reduce_neg2 hf', sub_eq_add_neg]

theorem val_sub_le_one2 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f - f') ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le hf hf')

theorem val_add_le_one2 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f + f') ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le hf hf')

theorem val_mul_le_one2 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f * f') ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' hf hf'

theorem red_pow {i : S.ι} {f : F} (hf : M.v i f ≤ 1) (n : ℕ) : M.red i (f ^ n) = M.red i f ^ n := by
  induction n with
  | zero => simpa using h.red_one i
  | succ n ih =>
    rw [pow_succ, h.addLe i _ _ (by rw [Valuation.map_pow]; exact pow_le_one₀ (by simp) hf) hf, ih, pow_succ]

theorem red_sum {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∑ j ∈ s, g j) = ∑ j ∈ s, M.red i (g j) ∧ M.v i (∑ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.reduce_zero5 i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.mulLe i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.val_add_le_one2 hga ih'.2⟩

theorem reduce_prod3 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∏ j ∈ s, g j) = ∏ j ∈ s, M.red i (g j) ∧ M.v i (∏ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.red_one i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.addLe i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.val_mul_le_one2 hga ih'.2⟩

theorem val_eq_one_iff_reduce_ne_zero {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.v i f = 1 ↔ M.red i f ≠ 0 := by
  rw [Ne, h.regularMem i f hf, not_lt]
  exact ⟨fun e => e.ge, fun e => le_antisymm hf e⟩

theorem red_inv {i : S.ι} {f : F} (hf : M.v i f = 1) : M.red i f⁻¹ = (M.red i f)⁻¹ := by
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hi : M.v i f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h1 := h.addLe i f f⁻¹ hf.le hi.le
  rw [mul_inv_cancel₀ hfNe, h.red_one i] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem red_div {i : S.ι} {f g : F} (hf : M.v i f ≤ 1) (hg : M.v i g = 1) :
    M.red i (f / g) = M.red i f / M.red i g := by
  have hi : M.v i g⁻¹ = 1 := by rw [map_inv₀, hg, inv_one]
  rw [div_eq_mul_inv, h.addLe i _ _ hf hi.le, h.red_inv hg, div_eq_mul_inv]

theorem red_zpow {i : S.ι} {f : F} (hf : M.v i f = 1) (n : ℤ) : M.red i (f ^ n) = M.red i f ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, h.red_pow hf.le]
  · have hm : M.v i (f ^ m) = 1 := by rw [Valuation.map_pow, hf, one_pow]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.red_inv hm, h.red_pow hf.le]

theorem red_eq_red_iff {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i f = M.red i f' ↔ M.v i (f - f') < 1 := by
  rw [← sub_eq_zero, ← h.red_sub hf hf']
  exact h.regularMem i _ (h.val_sub_le_one2 hf hf')

theorem val_smul3 (i : S.ι) (c : Ω) (f : F) : M.v i (c • f) = b c * M.v i f := by
  rw [Algebra.smul_def, Valuation.map_mul, h.ext]

theorem reduce_algebraMap_smul {i : S.ι} {c : L} (hc : b (algebraMap L Ω c) ≤ 1) {f : F} (hf : M.v i f ≤ 1) :
    M.red i (algebraMap L Ω c • f) = algebraMap L (S.K i) c * M.red i f := by
  rw [Algebra.smul_def, h.addLe i _ _ (by rw [h.ext]; exact hc) hf, h.chartRegular]

theorem reduce_algebraMap_of_close {i : S.ι} {c : Ω} {c0 : L} (hc0 : b (algebraMap L Ω c0) ≤ 1)
    (hc : b (c - algebraMap L Ω c0) < 1) : M.red i (algebraMap Ω F c) = algebraMap L (S.K i) c0 := by
  rw [← h.chartRegular i c0]
  have h0 : M.v i (algebraMap Ω F (algebraMap L Ω c0)) ≤ 1 := by rw [h.ext]; exact hc0
  have h1 : M.v i (algebraMap Ω F c) ≤ 1 := by
    rw [h.ext]
    calc b c = b ((c - algebraMap L Ω c0) + algebraMap L Ω c0) := by rw [sub_add_cancel]
      _ ≤ max (b (c - algebraMap L Ω c0)) (b (algebraMap L Ω c0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hc.le hc0
  rw [h.red_eq_red_iff h1 h0, ← map_sub, h.ext]
  exact hc

end IsReductionModel

end ReductionData5

section ScaledFields
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem NormalizedPlace.valuation_algebra_map_eq_one15 (b : NormalizedPlace L t) {a : L} (ha : a ≠ 0) : b.1 (algebraMap L Ω a) = 1 := b.2.1 a ha

theorem NormalizedPlace.valuation_algebra_map_le_one12 (b : NormalizedPlace L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (b.valuation_algebra_map_eq_one15 ha).le

theorem NormalizedPlace.exists_ne_zero_valuation_lt_one (b : NormalizedPlace L t) : ∃ c : Ω, c ≠ 0 ∧ b.1 c < 1 := by
  rcases b.2.2 with h | ⟨c, h⟩
  · have h' : size2 (b.1 t⁻¹) = 1 := by rw [map_inv₀, neg_log_inv, h]; norm_num
    obtain ⟨h1, h2⟩ := ne_zero_lt_one_of_negLog_eq_one             h'
    exact ⟨t⁻¹, fun e => h1 (by rw [e,     map_zero]), h2⟩
  · obtain ⟨h1, h2⟩ := ne_zero_lt_one_of_negLog_eq_one h
    exact ⟨_, fun e => h1 (by rw [e, map_zero]), h2⟩

theorem NormalizedPlace.exists_pow_lt2 (b : NormalizedPlace L t) {r : ℝ≥0} (hr : 0 < r) {c : Ω} (hc : b.1 c < 1) :
    ∃ N : ℕ, b.1 (c ^ N) < r := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr hc
  exact ⟨N, by rwa [map_pow]⟩

theorem FunctionFieldBase.exists_pow_eq2 (hB : FunctionFieldBase L t) (c : Ω) {k : ℕ} (hk : 0 < k) : ∃ ξ : Ω, ξ ^ k = c := by
  haveI := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq c hk

theorem FunctionFieldBase.infinite_base (hB : FunctionFieldBase L t) : Infinite L := by
  haveI := hB.baseClosed
  infer_instance

end ScaledFields

namespace NodalConfiguration
variable {L : Type} [Field L] (S : NodalConfiguration L)

theorem mem_int_image_iff {β : S.ComponentPlace} : β ∈ S.nodeSupport2 ↔ S.other4 β ≠ β := by
  unfold nodeSupport2
  rw [Set.Finite.mem_toFinset]
  rfl

theorem not_mem_branches_iff {β : S.ComponentPlace} : β ∉ S.nodeSupport2 ↔ S.other4 β = β := by
  rw [S.mem_int_image_iff, not_not]

theorem swap_involutive : Function.Involutive S.other4 := S.mapEq

theorem swap_injective2 : Function.Injective S.other4 := S.swap_involutive.injective

theorem swap_bijective2 : Function.Bijective S.other4 := S.swap_involutive.bijective

theorem swap_mem_branches_iff {β : S.ComponentPlace} : S.other4 β ∈ S.nodeSupport2 ↔ β ∈ S.nodeSupport2 := by
  rw [S.mem_int_image_iff, S.mem_int_image_iff, S.mapEq, ne_comm]

theorem infinite_unbranched_places (hI : infinitePlaces2) (i : S.ι) :
    {P : Place5 L (S.K i) | (⟨i, P⟩ : S.ComponentPlace) ∉ S.nodeSupport2}.Infinite := by
  haveI := hI L (S.K i)
  have hfin : {P : Place5 L (S.K i) | (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2}.Finite :=
    Set.Finite.preimage sigma_mk_injective.injOn S.nodeSupport2.finite_toSet
  have h2 := (Set.infinite_univ (α := Place5 L (S.K i))).diff hfin
  convert h2 using 1
  ext P
  simp

end NodalConfiguration

namespace GaussianRayAgreement
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

theorem over_sp (x : Place5 Ω F) : M.Over x (M.sp x) := Or.inl rfl

theorem over_swap_iff {x : Place5 Ω F} {β : S.ComponentPlace} : M.Over x (S.other4 β) ↔ M.Over x β := by
  unfold Over
  rw [S.mapEq]
  exact Or.comm

theorem eq_or_eq_partner_of_over {x : Place5 Ω F} {β γ : S.ComponentPlace} (hβ : M.Over x β) (hγ : M.Over x γ) :
    γ = β ∨ γ = S.other4 β := by
  rcases hβ with h1 | h1 <;> rcases hγ with h2 | h2
  · left
    rw [← h2, h1]
  · right
    calc γ = S.other4 (S.other4 γ) := (S.mapEq γ).symm
      _ = S.other4 β := by rw [← h2, h1]
  · right
    rw [← h2, h1]
  · left
    exact S.swap_injective2 (h2.symm.trans h1)

theorem local_ring_swap_eq (β : S.ComponentPlace) : M.CoordPolynomial (S.other4 β) = M.CoordPolynomial β := by
  ext a
  simp only [CoordPolynomial, Set.mem_setOf_eq, M.over_swap_iff, S.mapEq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

variable [IsCurveFunctionField Ω F]

def ring (hC : FunctionFieldInputs) (β : S.ComponentPlace) : Subring F where
  carrier := M.CoordPolynomial β
  zero_mem' := ⟨fun x _ => x.upperTail_zero2 0, by simp, by simp⟩
  one_mem' := ⟨fun x _ => by simpa using x.ordGe_zero_algebraMap hC.valZero (1 : Ω), by simp, by simp⟩
  add_mem' := fun {a a'} ha ha' => ⟨fun x hx => hC.dualSpan Ω F x 0 a a' (ha.1 x hx) (ha'.1 x hx),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.1 ha'.2.1),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.2 ha'.2.2)⟩
  mul_mem' := fun {a a'} ha ha' => ⟨fun x hx => by simpa using x.bounded_mul67 hC.existence3 (ha.1 x hx) (ha'.1 x hx),
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.1 ha'.2.1,
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.2 ha'.2.2⟩
  neg_mem' := fun {a} ha => ⟨fun x hx => x.bounded_neg7 hC.existence3 (ha.1 x hx),
    by rw [Valuation.map_neg]; exact ha.2.1, by rw [Valuation.map_neg]; exact ha.2.2⟩

theorem coe_ring (hC : FunctionFieldInputs) (β : S.ComponentPlace) : (M.ring hC β : Set F) = M.CoordPolynomial β := rfl

theorem mem_coordinateRing_criterion (hC : FunctionFieldInputs) (β : S.ComponentPlace) {a : F} : a ∈ M.ring hC β ↔ a ∈ M.CoordPolynomial β := Iff.rfl

theorem algebraMap_mem_ring_of_le_one (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} (h : IsReductionModel b M.toReductionData5) (β : S.ComponentPlace) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ M.CoordPolynomial β :=
  ⟨fun x _ => x.ordGe_zero_algebraMap hC.valZero c, by rw [h.ext]; exact hc, by rw [h.ext]; exact hc⟩

theorem pow_mem_ring (hC : FunctionFieldInputs) (β : S.ComponentPlace) {a : F} (ha : a ∈ M.CoordPolynomial β) (n : ℕ) : a ^ n ∈ M.CoordPolynomial β :=
  (M.ring hC β).pow_mem ha n

theorem sum_mem_ring (hC : FunctionFieldInputs) (β : S.ComponentPlace) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.CoordPolynomial β) : ∑ j ∈ s, g j ∈ M.CoordPolynomial β :=
  (M.ring hC β).sum_mem hg

theorem prod_mem_ring (hC : FunctionFieldInputs) (β : S.ComponentPlace) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.CoordPolynomial β) : ∏ j ∈ s, g j ∈ M.CoordPolynomial β :=
  (M.ring hC β).prod_mem hg

end GaussianRayAgreement


section Values
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F)

namespace Place5

theorem sub_val_upperTail_one (hC : FunctionFieldInputs) {a : F} (ha : P.OrderAtLeast3 0 a) : P.OrderAtLeast3 1 (a - algebraMap k F (P.val a)) :=
  P.sub_val_upperTail hC.valMul ha

theorem val_one2 (hC : FunctionFieldInputs) : P.val (1 : F) = 1 := by
  simpa using P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul (1 : k)

theorem val_neg2 (hC : FunctionFieldInputs) {a : F} (ha : P.OrderAtLeast3 0 a) : P.val (-a) = -P.val a := by
  apply P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
  have h : -a - algebraMap k F (-P.val a) = -(a - algebraMap k F (P.val a)) := by rw [map_neg]; ring
  rw [h]
  exact P.bounded_neg7 hC.existence3 (P.sub_val_upperTail_one hC ha)

theorem val_sub18 (hC : FunctionFieldInputs) {a a' : F} (ha : P.OrderAtLeast3 0 a) (ha' : P.OrderAtLeast3 0 a') :
    P.val (a - a') = P.val a - P.val a' := by
  rw [sub_eq_add_neg, P.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul ha (P.bounded_neg7 hC.existence3 ha'),
    P.val_neg2 hC ha', sub_eq_add_neg]

theorem regular_pow3 (hC : FunctionFieldInputs) {a : F} (ha : P.OrderAtLeast3 0 a) (n : ℕ) : P.OrderAtLeast3 0 (a ^ n) := by
  induction n with
  | zero => simpa using P.ordGe_zero_algebraMap hC.valZero (1 : k)
  | succ n ih => simpa [pow_succ] using P.bounded_mul67 hC.existence3 ih ha

theorem val_pow2 (hC : FunctionFieldInputs) {a : F} (ha : P.OrderAtLeast3 0 a) (n : ℕ) : P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero => simpa using P.val_one2 hC
  | succ n ih =>
    rw [pow_succ, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.regular_pow3 hC ha n) ha, ih,
      pow_succ]

theorem val_eq_zero_iff (hC : FunctionFieldInputs) {a : F} (ha : P.OrderAtLeast3 0 a) : P.val a = 0 ↔ P.OrderAtLeast3 1 a := by
  constructor
  · intro h
    simpa [h] using P.sub_val_upperTail_one hC ha
  · intro h
    exact P.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (by simpa using h)

theorem val_ne_zero_iff2 (hC : FunctionFieldInputs) {a : F} (ha0 : a ≠ 0) (ha : P.OrderAtLeast3 0 a) : P.val a ≠ 0 ↔ P.order3 a = 0 := by
  rw [Ne, P.val_eq_zero_iff hC ha, P.upperTail_iff_of_ne_zero ha0]
  have := (P.upperTail_iff_of_ne_zero ha0).mp ha
  omega

theorem inv_upperTail_zero (hC : FunctionFieldInputs) {a : F} (ha0 : a ≠ 0) (ha : P.order3 a = 0) : P.OrderAtLeast3 0 a⁻¹ :=
  Or.inr (by rw [P.valuation_order_inv hC.existence3 ha0, ha]; rfl)

theorem val_inv23 (hC : FunctionFieldInputs) {a : F} (ha0 : a ≠ 0) (ha : P.order3 a = 0) : P.val a⁻¹ = (P.val a)⁻¹ := by
  have h1 := P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (Or.inr ha.ge) (P.inv_upperTail_zero hC ha0 ha)
  rw [mul_inv_cancel₀ ha0, P.val_one2 hC] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem val_div5 (hC : FunctionFieldInputs) {a a' : F} (ha : P.OrderAtLeast3 0 a) (ha0 : a' ≠ 0) (ha' : P.order3 a' = 0) :
    P.val (a / a') = P.val a / P.val a' := by
  rw [div_eq_mul_inv, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul ha (P.inv_upperTail_zero hC ha0 ha'),
    P.val_inv23 hC ha0 ha', div_eq_mul_inv]

theorem val_zpow (hC : FunctionFieldInputs) {a : F} (ha0 : a ≠ 0) (ha : P.order3 a = 0) (n : ℤ) :
    P.val (a ^ n) = P.val a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, P.val_pow2 hC (Or.inr ha.ge)]
  · have hm : P.order3 (a ^ m) = 0 := by rw [P.order_pow18 hC.existence3 ha0, ha, mul_zero]
    rw [zpow_neg, zpow_neg, zpow_natCast,  zpow_natCast, P.val_inv23 hC (pow_ne_zero m ha0) hm,
      P.val_pow2 hC (Or.inr ha.ge)]

theorem val_smul2 (hC : FunctionFieldInputs) (c : k) {a : F} (ha : P.OrderAtLeast3 0 a) : P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (P.ordGe_zero_algebraMap hC.valZero c) ha,
    P.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul]

theorem order_add_eq_left_of_lt2 (hC : FunctionFieldInputs) {a a' : F} (ha : a ≠ 0) (h : P.order3 a < P.order3 a') :
    P.order3 (a + a') = P.order3 a := by
  have hM := hC.existence3
  have hA := hC.dualSpan
  have h1 : P.OrderAtLeast3 (P.order3 a) (a + a') := hA k F P _ a a' (Or.inr le_rfl) (Or.inr h.le)
  have hs : a + a' ≠ 0 := by
    intro e
    have e2 : a = -a' := eq_neg_of_add_eq_zero_left e
    rw [e2, P.order_neg10 hM] at h
    exact lt_irrefl _ h
  rcases h1 with e | h1
  · exact absurd e hs
  by_contra hNonzero
  have h2 : P.OrderAtLeast3 (P.order3 a + 1) (a + a') := Or.inr (by omega)
  have h3 : P.OrderAtLeast3 (P.order3 a + 1) a' := Or.inr (by omega)
  have h4 := P.bounded_sub8 hM hA h2 h3
  rw [add_sub_cancel_right] at h4
  rcases h4 with e | e
  · exact ha e
  · omega

theorem order_add_of_ne (hC : FunctionFieldInputs) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : P.order3 a ≠ P.order3 a') :
    P.order3 (a + a') = min (P.order3 a) (P.order3 a') := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [P.order_add_eq_left_of_lt2 hC ha h', min_eq_left h'.le]
  · rw [add_comm, P.order_add_eq_left_of_lt2 hC ha' h', min_eq_right h'.le]

end Place5

end Values

section Transport
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem Place5.ext_of_ring_eq {P Q : Place5 k F} (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def SemilinearFieldIso.symm (φ : SemilinearFieldIso k F F') : SemilinearFieldIso k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

theorem Place5.transport_symm_transport2 (φ : SemilinearFieldIso k F F') (P : Place5 k F) : (P.mapPlace φ).mapPlace φ.symm = P := by
  apply Place5.ext_of_ring_eq
  ext a
  simp [Place5.mapPlace, SemilinearFieldIso.symm, ValuationSubring.mem_comap]

theorem Place5.transport_transport_symm (φ : SemilinearFieldIso k F F') (Q : Place5 k F') : (Q.mapPlace φ.symm).mapPlace φ = Q := by
  apply Place5.ext_of_ring_eq
  ext a
  simp [Place5.mapPlace, SemilinearFieldIso.symm, ValuationSubring.mem_comap]

theorem Place5.transport_bijective (φ : SemilinearFieldIso k F F') : Function.Bijective (Place5.mapPlace (k := k) φ) :=
  Function.bijective_iff_has_inverse.mpr ⟨Place5.mapPlace φ.symm, Place5.transport_symm_transport2 φ, Place5.transport_transport_symm φ⟩

end Transport

namespace GaussianRayAgreement
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

def branchOrder (β : S.ComponentPlace) (a : F) : ℤ := ∑ᶠ (x) (_ : M.Over x β), x.order3 a

theorem localOrder_eq_finset_sum (β : S.ComponentPlace) (a : F) (s : Finset (Place5 Ω F))
    (hs : ∀ x, M.Over x β → x.order3 a ≠ 0 → x ∈ s) :
    M.branchOrder β a = ∑ x ∈ s, if M.Over x β then x.order3 a else 0 := by
  unfold branchOrder
  have e : (fun x => ∑ᶠ (_ : M.Over x β), x.order3 a) = fun x => if M.Over x β then x.order3 a else 0 :=
    funext fun x => finsum_eq_if
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  split_ifs at hx with h
  · exact hs x h hx
  · exact absurd rfl hx

variable [IsCurveFunctionField Ω F]

theorem order_sum_mul (hC : FunctionFieldInputs) (β : S.ComponentPlace) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    M.branchOrder β (a * a') = M.branchOrder β a + M.branchOrder β a' := by
  have hM := hC.existence3
  let s := (hC.finiteSupport2 Ω F a ha).toFinset ∪ (hC.finiteSupport2 Ω F a' ha').toFinset
  have h1 : ∀ x : Place5 Ω F, M.Over x β → x.order3 (a * a') ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [hM Ω F x a a' ha ha'] at hx
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : Place5 Ω F, M.Over x β → x.order3 a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  have h3 : ∀ x : Place5 Ω F, M.Over x β → x.order3 a' ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.localOrder_eq_finset_sum β _ s h1, M.localOrder_eq_finset_sum β _ s h2, M.localOrder_eq_finset_sum β _ s h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact hM Ω F x a a' ha ha'
  · rfl

theorem localOrder_inv2 (hC : FunctionFieldInputs) (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) : M.branchOrder β a⁻¹ = -M.branchOrder β a := by
  let s := (hC.finiteSupport2 Ω F a ha).toFinset
  have h1 : ∀ x : Place5 Ω F, M.Over x β → x.order3 a⁻¹ ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [x.valuation_order_inv hC.existence3 ha] at hx
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : Place5 Ω F, M.Over x β → x.order3 a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.localOrder_eq_finset_sum β _ s h1, M.localOrder_eq_finset_sum β _ s h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact x.valuation_order_inv hC.existence3 ha
  · rfl

theorem localOrder_algebraMap (hC : FunctionFieldInputs) (β : S.ComponentPlace) {c : Ω} (hc : c ≠ 0) : M.branchOrder β (algebraMap Ω F c) = 0 := by
  rw [M.localOrder_eq_finset_sum β _ ∅ fun x _ hx => absurd (hC.valZero Ω F x c hc) hx]
  simp

theorem localOrder_smul2 (hC : FunctionFieldInputs) (β : S.ComponentPlace) {c : Ω} (hc : c ≠ 0) (a : F) : M.branchOrder β (c • a) = M.branchOrder β a := by
  unfold branchOrder
  rw [Algebra.smul_def]
  congr 1
  funext x
  rw [x.order_const_mul hC.existence3 hC.valZero hc]

theorem localOrder_pow (hC : FunctionFieldInputs) (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) (n : ℕ) : M.branchOrder β (a ^ n) = n * M.branchOrder β a := by
  induction n with
  | zero => simpa using M.localOrder_algebraMap hC β (one_ne_zero (α := Ω))
  | succ n ih =>
    rw [pow_succ, M.order_sum_mul hC β (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem branchOrder_zpow (hC : FunctionFieldInputs) (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) (n : ℤ) : M.branchOrder β (a ^ n) = n * M.branchOrder β a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, M.localOrder_pow hC β ha]
  · rw [zpow_neg, zpow_natCast, M.localOrder_inv2 hC β (pow_ne_zero m ha), M.localOrder_pow hC β ha]
    ring

end GaussianRayAgreement

namespace GaussianRayAgreement
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

theorem localOrder_eq_support_sum (hC : FunctionFieldInputs) (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) :
    M.branchOrder β a = ∑ x ∈ (hC.finiteSupport2 Ω F a ha).toFinset, if M.Over x β then x.order3 a else 0 :=
  M.localOrder_eq_finset_sum β a _ fun x _ hx => by simp [hx]

theorem term_nonneg_of_regular {β : S.ComponentPlace} {a : F} (hp : ∀ x, M.Over x β → x.OrderAtLeast3 0 a) (ha : a ≠ 0) (x : Place5 Ω F) :
    0 ≤ if M.Over x β then x.order3 a else 0 := by
  split_ifs with h
  · exact (x.upperTail_iff_of_ne_zero ha).mp (hp x h)
  · exact le_rfl

theorem localOrder_nonneg (hC : FunctionFieldInputs) {β : S.ComponentPlace} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.OrderAtLeast3 0 a) :
    0 ≤ M.branchOrder β a := by
  rw [M.localOrder_eq_support_sum hC β ha]
  exact Finset.sum_nonneg fun x _ => M.term_nonneg_of_regular hp ha x

theorem order_le_localOrder (hC : FunctionFieldInputs) {β : S.ComponentPlace} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.OrderAtLeast3 0 a)
    {x : Place5 Ω F} (hx : M.Over x β) : x.order3 a ≤ M.branchOrder β a := by
  by_cases h0 : x.order3 a = 0
  · rw [h0]
    exact M.localOrder_nonneg hC ha hp
  rw [M.localOrder_eq_support_sum hC β ha]
  have hmem : x ∈ (hC.finiteSupport2 Ω F a ha).toFinset := by simp [h0]
  have := Finset.single_le_sum (fun y _ => M.term_nonneg_of_regular hp ha y) hmem
  simpa [hx] using this

theorem localOrder_eq_zero_iff (hC : FunctionFieldInputs) {β : S.ComponentPlace} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.OrderAtLeast3 0 a) :
    M.branchOrder β a = 0 ↔ ∀ x, M.Over x β → x.order3 a = 0 := by
  rw [M.localOrder_eq_support_sum hC β ha, Finset.sum_eq_zero_iff_of_nonneg fun x _ => M.term_nonneg_of_regular hp ha x]
  constructor
  · intro h x hx
    by_contra h0
    have := h x (by simp [h0])
    simp [hx, h0] at this
  · intro h x _
    split_ifs with hx
    · exact h x hx
    · rfl

end GaussianRayAgreement

end ArithmeticCore.ValuedFunctionFields
