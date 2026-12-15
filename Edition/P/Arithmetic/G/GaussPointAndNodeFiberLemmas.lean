/- Reading edition
Proves basic lemmas on Gauss points, node pairings, fiberwise divisor degrees and
pushforwards, orders of products, elements close to one, unit conditions at nodes, and
scaling elements to valuation one.
-/

import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open scoped NNReal Classical

section Dense
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem NormalizedPlace.exists_ne_zero_valuation_between (hB : FunctionFieldBase L t) (b : NormalizedPlace L t) {s s' : ℝ≥0} (h : s < s') :
    ∃ c : Ω, c ≠ 0 ∧ s < b.1 c ∧ b.1 c < s' := by
  obtain ⟨c0, hc0, hlt⟩ := b.exists_ne_zero_valuation_lt_one
  have hr0 : b.1 c0 ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hlr : 0 < size2 (b.1 c0) := (negLog_pos_iff hr0).mpr hlt
  have hs' : 0 < s' := lt_of_le_of_lt zero_le h
  have hs1 : 0 < max s (s' / 2) := lt_of_lt_of_le (half_pos hs') (le_max_right _ _)
  have hSupport7 : max s (s' / 2) < s' := max_lt h (half_lt_self hs')
  have hlg : size2 s' < size2 (max s (s' / 2)) :=
    not_le.mp fun hh => absurd ((negLog_le_iff hs1.ne' hs'.ne').mp hh) (not_le.mpr hSupport7)
  obtain ⟨q, hqLower, hTwoLe7⟩ := exists_rat_btwn (div_lt_div_of_pos_right hlg hlr)
  rw [div_lt_iff₀ hlr] at hqLower
  rw [lt_div_iff₀ hlr] at hTwoLe7
  obtain ⟨ξ, hξ⟩ := hB.exists_pow_eq2 (c0 ^ q.num) q.den_pos
  have hXiNeZero : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow q.den_pos.ne'] at hξ
    exact zpow_ne_zero _ hc0 hξ.symm
  have hNz2 : b.1 ξ ≠ 0 := (Valuation.ne_zero_iff _).mpr hXiNeZero
  have key : size2 (b.1 ξ) = q * size2 (b.1 c0) := by
    have e := congrArg (fun y => size2 (b.1 y)) hξ
    simp only [map_pow, map_zpow₀, neg_log_pow, neg_log_zpow] at e
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
    linarith
  refine ⟨ξ, hXiNeZero, ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left s (s' / 2)) ?_
    by_contra hh
    push_neg at hh
    have := (negLog_le_iff hs1.ne' hNz2).mpr hh
    linarith
  · by_contra hh
    push_neg at hh
    have := (negLog_le_iff hNz2 hs'.ne').mpr hh
    linarith

end Dense

theorem exists_involution_transversal {α : Type} (f : α → α) (s : Finset α) (hs : ∀ a ∈ s, f a ∈ s) (hf : ∀ a ∈ s, f (f a) = a)
    (hNonzero : ∀ a ∈ s, f a ≠ a) (p : α → Prop) (hp : ∀ a ∈ s, p a ∨ p (f a)) :
    ∃ t ⊆ s, (∀ a ∈ s, a ∈ t ↔ f a ∉ t) ∧ (∀ a ∈ t, p a) ∧ 2 * t.card = s.card := by
  letI : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ a ∈ s, a ∈ s.filter (fun a => p a ∧ (p (f a) → a < f a)) ↔
      f a ∉ s.filter (fun a => p a ∧ (p (f a) → a < f a)) := by
    intro a ha
    have hfa2 := hs a ha
    have h1 : a ≠ f a := (hNonzero a ha).symm
    have degree_blockSum_ge := lt_trichotomy a (f a)
    have hAsymm : a < f a → ¬ f a < a := fun h2 => lt_asymm h2
    have hpa := hp a ha
    simp only [Finset.mem_filter, hf a ha, ha, hfa2, true_and]
    tauto
  refine ⟨s.filter (fun a => p a ∧ (p (f a) → a < f a)), Finset.filter_subset _ _, key,
    fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  set t := s.filter (fun a => p a ∧ (p (f a) → a < f a)) with ht
  have htSpec : t ⊆ s := Finset.filter_subset _ _
  have hs2 : s \ t = t.image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxt⟩
      refine ⟨f x, ?_, hf x hx⟩
      by_contra h
      exact hxt ((key x hx).mpr h)
    · rintro ⟨a, hat, rfl⟩
      exact ⟨hs a (htSpec hat), (key a (htSpec hat)).mp hat⟩
  have hinj : Set.InjOn f t := fun a ha a' ha' h => by
    rw [← hf a (htSpec ha), ← hf a' (htSpec ha'), h]
  have hc := Finset.card_sdiff_add_card_eq_card htSpec
  rw [hs2, Finset.card_image_of_injOn hinj] at hc
  omega

namespace IsGaussValuation2
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {z : F}

theorem apply_eq_one (h : IsGaussValuation2 b w z) : w z = 1 := by
  have := (h 0).2
  simp only [map_zero, sub_zero] at this
  rw [this]
  exact max_eq_left zero_le

theorem algebraMap_apply2 (h : IsGaussValuation2 b w z) (c : Ω) : w (algebraMap Ω F c) = b c := (h c).1

theorem apply_smul (h : IsGaussValuation2 b w z) (c : Ω) (f : F) : w (c • f) = b c * w f := by
  rw [Algebra.smul_def, map_mul, h.algebraMap_apply2]

theorem ne_zero8 (h : IsGaussValuation2 b w z) : z ≠ 0 := by
  intro hz
  have := h.apply_eq_one
  rw [hz, map_zero] at this
  exact zero_ne_one this

theorem inv2 (h : IsGaussValuation2 b w z) : IsGaussValuation2 b w z⁻¹ := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have hz := h.ne_zero8
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero, map_inv₀, h.apply_eq_one, inv_one]
    exact (max_eq_left zero_le).symm
  · have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have e : z⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c) * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
      rw [map_inv₀]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀ w z, h.apply_eq_one, inv_one, mul_one, (h c).1, (h c⁻¹).2,
      mul_max_of_nonneg _ _ zero_le, mul_one, map_inv₀, mul_inv_cancel₀ hbc, max_comm]

theorem smul_of_unit (h : IsGaussValuation2 b w z) {e : Ω} (he : b e = 1) : IsGaussValuation2 b w (e • z) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact zero_ne_one he
  intro c
  refine ⟨(h c).1, ?_⟩
  have hm : e * (c / e) = c := by field_simp
  have eq : e • z - algebraMap Ω F c = e • (z - algebraMap Ω F (c / e)) := by
    rw [smul_sub, Algebra.smul_def e (algebraMap Ω F (c / e)), ← map_mul, hm]
  rw [eq, h.apply_smul, he, one_mul, (h _).2, map_div₀, he, div_one]

theorem of_close (h : IsGaussValuation2 b w z) {z' : F} (hz : w (z' - z) < 1) : IsGaussValuation2 b w z' := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have e : z' - algebraMap Ω F c = (z - algebraMap Ω F c) + (z' - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, (h c).2]
  rw [(h c).2]
  exact lt_of_lt_of_le hz (le_max_left _ _)

theorem sub_const_of_scaled {x : F} {c : Ω} (hc : c ≠ 0) (h : IsGaussValuation2 b w (x / algebraMap Ω F c)) (ξ : Ω) :
    w (x - algebraMap Ω F ξ) = max (b c) (b ξ) := by
  have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : x - algebraMap Ω F ξ =
      algebraMap Ω F c * (x / algebraMap Ω F c - algebraMap Ω F (ξ / c)) := by
    rw [map_div₀]
    field_simp
  rw [e, map_mul, (h c).1, (h _).2, mul_max_of_nonneg _ _ zero_le, mul_one, map_div₀]
  congr 1
  field_simp

end IsGaussValuation2

namespace NodalConfiguration
variable {L : Type} [Field L] (S : NodalConfiguration L)

theorem sum_node_count_eq_card : ∑ i, S.val i = S.nodeSupport2.card := by
  unfold NodalConfiguration.val
  exact (Finset.card_eq_sum_card_fiberwise fun β _ => Finset.mem_univ β.1).symm

theorem sum_partner_eq_sum {N : Type} [AddCommMonoid N] (g : S.ComponentPlace → N) :
    ∑ β ∈ S.nodeSupport2, g (S.other4 β) = ∑ β ∈ S.nodeSupport2, g β :=
  Finset.sum_nbij' S.other4 S.other4 (fun _ h => S.swap_mem_branches_iff.mpr h) (fun _ h => S.swap_mem_branches_iff.mpr h)
    (fun β _ => S.mapEq β) (fun β _ => S.mapEq β) (fun _ _ => rfl)

theorem sum_degree_eq_sum_support (E : ∀ i, Divisor2 L (S.K i)) (T : Finset S.ComponentPlace)
    (hT : ∀ i P, E i P ≠ 0 → (⟨i, P⟩ : S.ComponentPlace) ∈ T) :
    ∑ i, (E i).indexWeight = ∑ β ∈ T, E β.1 β.2 := by
  have h1 : ∀ i, (E i).indexWeight = ∑ P ∈ T.preimage (Sigma.mk i) sigma_mk_injective.injOn, E i P := by
    intro i
    unfold Divisor2.indexWeight
    refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => rfl
    intro P hP
    rw [Finset.mem_preimage]
    exact hT i P (Finsupp.mem_support_iff.mp hP)
  have hT' : T = Finset.univ.sigma fun i => T.preimage (Sigma.mk i) sigma_mk_injective.injOn := by
    ext ⟨i, P⟩
    simp
  rw [hT', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h1 i

end NodalConfiguration

namespace GaussianRayAgreement
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

def eval2 (β : S.ComponentPlace) (D : Divisor2 Ω F) : ℤ := D.sum fun x k => if M.sp x = β then k else 0

theorem fiber_degree_eq_zero {β : S.ComponentPlace} {D : Divisor2 Ω F} (h : ∀ x ∈ D.support, M.sp x ≠ β) : M.eval2 β D = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (h x hx)

theorem degree_eq_sum_fiber (D : Divisor2 Ω F) (T : Finset S.ComponentPlace) (hT : ∀ x ∈ D.support, M.sp x ∈ T) :
    D.indexWeight = ∑ β ∈ T, M.eval2 β D := by
  unfold eval2 Divisor2.indexWeight Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, if_pos (hT x hx)]

theorem finsum_over_eq_fiber (D : Divisor2 Ω F) (β : S.ComponentPlace) :
    ∑ᶠ (x) (_ : M.Over x β), D x = M.eval2 β D + if β ∈ S.nodeSupport2 then M.eval2 (S.other4 β) D else 0 := by
  have e : (fun x => ∑ᶠ (_ : M.Over x β), D x) = fun x => if M.Over x β then D x else 0 :=
    funext fun x => finsum_eq_if
  have hsub : (Function.support fun x => if M.Over x β then D x else 0) ⊆ ↑D.support := by
    intro x hx
    rw [Function.mem_support] at hx
    split_ifs at hx with h
    · exact Finsupp.mem_support_iff.mpr hx
    · exact absurd rfl hx
  rw [e, finsum_eq_sum_of_support_subset _ hsub]
  unfold eval2 Finsupp.sum
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hNonzero : S.other4 β ≠ β := S.mem_int_image_iff.mp hn
    unfold Over
    by_cases h1 : M.sp x = β
    · simp [h1, Ne.symm hNonzero]
    · by_cases h2 : M.sp x = S.other4 β <;> simp [h1, h2, hNonzero]
  · have ho : S.other4 β = β := S.not_mem_branches_iff.mp hn
    rw [add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : M.sp x = β <;> simp [Over, h1, ho]

theorem push_eq_genericFiber (E : Divisor2 Ω F) (i : S.ι) (P : Place5 L (S.K i)) : M.push E i P = M.eval2 ⟨i, P⟩ E := by
  have hfin : (Function.support fun P : Place5 L (S.K i) =>
      E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0).Finite := by
    apply Set.Finite.subset (Set.Finite.preimage sigma_mk_injective.injOn (E.support.image M.sp).finite_toSet)
    intro P hP
    rw [Function.mem_support] at hP
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ E.support, M.sp x = ⟨i, P⟩ := by
      by_contra hno
      push_neg at hno
      exact hP (Finset.sum_eq_zero fun x hx => if_neg (hno x hx))
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, hxe⟩
  unfold push
  rw [Divisor2.assemble_apply _ hfin P]
  rfl

theorem push_zero (i : S.ι) : M.push 0 i = 0 := by
  ext P
  rw [M.push_eq_genericFiber]
  simp [eval2]

theorem degree_push2 (E : Divisor2 Ω F) : ∑ i, (M.push E i).indexWeight = E.indexWeight := by
  rw [S.sum_degree_eq_sum_support (M.push E) (E.support.image M.sp) ?_,
    M.degree_eq_sum_fiber E _ fun x hx => Finset.mem_image_of_mem _ hx]
  · exact Finset.sum_congr rfl fun β _ => M.push_eq_genericFiber E β.1 β.2
  · intro i P hP
    rw [M.push_eq_genericFiber] at hP
    by_contra hno
    exact hP (M.fiber_degree_eq_zero fun x hx h => hno (h ▸ Finset.mem_image_of_mem _ hx))

variable [IsCurveFunctionField Ω F]

theorem order_one_eq_zero6 (hC : FunctionFieldInputs) (β : S.ComponentPlace) : M.branchOrder β 1 = 0 := by
  have := M.localOrder_algebraMap hC β (one_ne_zero (α := Ω))
  rwa [map_one] at this

theorem order_prod6 (hC : FunctionFieldInputs) (β : S.ComponentPlace) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ≠ 0) : M.branchOrder β (∏ i ∈ s, g i) = ∑ i ∈ s, M.branchOrder β (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.order_one_eq_zero6 hC β
  | insert j s hj ih =>
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, M.order_sum_mul hC β (hg j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hg'), ih hg']

theorem order_finsupp_prod (hC : FunctionFieldInputs) (β : S.ComponentPlace) {α N : Type} [Zero N] (f : α →₀ N) (g : α → N → F)
    (hg : ∀ a ∈ f.support, g a (f a) ≠ 0) : M.branchOrder β (f.prod g) = f.sum fun a m => M.branchOrder β (g a m) :=
  M.order_prod6 hC β _ _ hg

end GaussianRayAgreement

theorem ValuationNearOne.apply_eq_one_of_close_one {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rwa [map_one]), map_one]

theorem ValuationNearOne.inv_close_one {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v (a⁻¹ - 1) < 1 := by
  have h1 := ValuationNearOne.apply_eq_one_of_close_one v h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact h

theorem ValuationNearOne.mul_close_one {K : Type} [Field K] (v : Valuation K ℝ≥0) {a a' : K} (h : v (a - 1) < 1)
    (h' : v (a' - 1) < 1) : v (a * a' - 1) < 1 := by
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt v ?_ h'
  rw [map_mul, ValuationNearOne.apply_eq_one_of_close_one v h', mul_one]
  exact h

section Auxiliary25
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F)

theorem Place5.order_eq_zero_of_close_one (hC : FunctionFieldInputs) {a : F} (h : P.OrderAtLeast3 1 (a - 1)) : P.order3 a = 0 := by
  by_cases hZero56 : a - 1 = 0
  · rw [sub_eq_zero.mp hZero56]
    exact P.order_one13 hC.existence3
  · have h1 : 1 ≤ P.order3 (a - 1) := (P.upperTail_iff_of_ne_zero hZero56).mp h
    have e : a = 1 + (a - 1) := by ring
    rw [e, P.order_add_eq_left_of_lt2 hC one_ne_zero (by rw [P.order_one13 hC.existence3]; omega), P.order_one13 hC.existence3]

theorem Place5.ne_zero_of_close_one (hC : FunctionFieldInputs) {a : F} (h : P.OrderAtLeast3 1 (a - 1)) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · simp at h
  · rw [zero_sub, P.order_neg10 hC.existence3, P.order_one13 hC.existence3] at h
    omega

theorem Place5.inv_close_one_at_place (hC : FunctionFieldInputs) {a : F} (h : P.OrderAtLeast3 1 (a - 1)) : P.OrderAtLeast3 1 (a⁻¹ - 1) := by
  have h0 := P.order_eq_zero_of_close_one hC h
  have ha := P.ne_zero_of_close_one hC h
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e]
  simpa using P.bounded_mul67 hC.existence3 (P.bounded_neg7 hC.existence3 h) (P.inv_upperTail_zero hC ha h0)

theorem Place5.mul_close_one_at_place (hC : FunctionFieldInputs) {a a' : F} (h : P.OrderAtLeast3 1 (a - 1)) (h' : P.OrderAtLeast3 1 (a' - 1)) :
    P.OrderAtLeast3 1 (a * a' - 1) := by
  have h0 : P.OrderAtLeast3 0 a' := Or.inr (P.order_eq_zero_of_close_one hC h').symm.le
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  exact hC.dualSpan k F P 1 _ _ (by simpa using P.bounded_mul67 hC.existence3 h h0) h'

end Auxiliary25

namespace GaussianRayAgreement
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
variable {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {b : Valuation Ω ℝ≥0} {β : S.ComponentPlace} {u u' : F}

theorem One.ne_zero8 (h : M.One b β u) : u ≠ 0 := by
  intro hu
  have := (h.2 β (Set.mem_insert _ _)).1
  rw [hu, map_zero] at this
  exact zero_ne_one this

theorem One.partner_valuation_eq_one (h : M.One b β u) : M.v (S.other4 β).1 u = 1 :=
  (h.2 (S.other4 β) (Set.mem_insert_of_mem _ rfl)).1

theorem One.mem_coordinateRing (h : M.One b β u) : u ∈ M.CoordPolynomial β :=
  ⟨fun x hx => Or.inr (h.1 x hx).1.symm.le, (h.2 β (Set.mem_insert _ _)).1.le, h.partner_valuation_eq_one.le⟩

theorem One.inv_mem_coordinate_set (hC : FunctionFieldInputs) (h : M.One b β u) : u⁻¹ ∈ M.CoordPolynomial β := by
  have hu := h.ne_zero8
  refine ⟨fun x hx => Or.inr ?_, ?_, ?_⟩
  · rw [x.valuation_order_inv hC.existence3 hu, (h.1 x hx).1, neg_zero]
  · rw [map_inv₀, (h.2 β (Set.mem_insert _ _)).1, inv_one]
  · rw [map_inv₀, h.partner_valuation_eq_one, inv_one]

theorem one_is_node_unit (hC : FunctionFieldInputs) (hV : IsReductionModel b M.toReductionData5) (β : S.ComponentPlace) : M.One b β 1 := by
  refine ⟨fun x _ => ⟨x.order_one13 hC.existence3, ?_⟩, fun β' _ => ⟨map_one _, ?_⟩⟩
  · rw [x.val_one2 hC, sub_self, map_zero]
    exact zero_lt_one
  · rw [hV.red_one, sub_self]
    exact Or.inl rfl

theorem One.inv2 (hC : FunctionFieldInputs) (hV : IsReductionModel b M.toReductionData5) (h : M.One b β u) : M.One b β u⁻¹ := by
  have hu := h.ne_zero8
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    refine ⟨by rw [x.valuation_order_inv hC.existence3 hu, h0, neg_zero], ?_⟩
    rw [x.val_inv23 hC hu h0]
    exact ValuationNearOne.inv_close_one b h1
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    refine ⟨by rw [map_inv₀, h0, inv_one], ?_⟩
    rw [hV.red_inv h0]
    exact β'.2.inv_close_one_at_place hC h1

theorem One.mul (hC : FunctionFieldInputs) (hV : IsReductionModel b M.toReductionData5) (h : M.One b β u) (h' : M.One b β u') :
    M.One b β (u * u') := by
  have hu := h.ne_zero8
  have hu' := h'.ne_zero8
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    obtain ⟨hVal14, hHigher⟩ := h'.1 x hx
    refine ⟨by rw [hC.existence3 Ω F x u u' hu hu', h0, hVal14, add_zero], ?_⟩
    rw [x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (Or.inr h0.symm.le) (Or.inr hVal14.symm.le)]
    exact ValuationNearOne.mul_close_one b h1 hHigher
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    obtain ⟨hVal14, hHigher⟩ := h'.2 β' hβ'
    refine ⟨by rw [map_mul, h0, hVal14, mul_one], ?_⟩
    rw [hV.addLe β'.1 u u' h0.le hVal14.le]
    exact β'.2.mul_close_one_at_place hC h1 hHigher

theorem node_unit_partner_iff : M.One b (S.other4 β) u ↔ M.One b β u := by
  unfold One
  simp only [M.over_swap_iff, S.mapEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun β' hβ' => h2 β' ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ' ⊢ <;> tauto

theorem One.valuation_eq_one_of_bounded (hC : FunctionFieldInputs) (h : M.One b β u) (w : Valuation F ℝ≥0)
    (hw : ∀ a ∈ M.CoordPolynomial β, w a ≤ 1) : w u = 1 := by
  have h1 := hw u h.mem_coordinateRing
  have h2 := hw _ (h.inv_mem_coordinate_set hC)
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w (u * u⁻¹) := by rw [mul_inv_cancel₀ h.ne_zero8, map_one]
    _ = w u * w u⁻¹ := map_mul _ _ _
    _ ≤ w u * 1 := by gcongr
    _ = w u := mul_one _

end GaussianRayAgreement

section Specialisation2
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
variable {S : NodalConfiguration L} {X : Frame Ω F}

theorem IsAdaptedModel.node_values_agree {b : Valuation Ω ℝ≥0} {M : GaussianRayAgreement Ω F S} (h : IsAdaptedModel X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1) {β : S.ComponentPlace} {a : F} (ha : a ∈ M.CoordPolynomial β) :
    β.2.val (M.red β.1 a) = (S.other4 β).2.val (M.red (S.other4 β).1 a) := by
  obtain ⟨x, hx⟩ := h.exists_gauss_norm_eq_weighted_coeff β
  have h1 := (h.value β a ha).2 x hx
  have h2 := (h.value (S.other4 β) a (by rw [M.local_ring_swap_eq]; exact ha)).2 x (M.over_swap_iff.mpr hx)
  by_contra hNonzero
  have hb1 := hb _ (sub_ne_zero.mpr hNonzero)
  have e : algebraMap L Ω (β.2.val (M.red β.1 a) - (S.other4 β).2.val (M.red (S.other4 β).1 a)) =
      (x.val a - algebraMap L Ω ((S.other4 β).2.val (M.red (S.other4 β).1 a))) +
        -(x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) := by
    rw [map_sub]
    ring
  rw [e] at hb1
  have hlt := Valuation.map_add_lt b h2 (by rw [Valuation.map_neg]; exact h1)
  rw [hb1] at hlt
  exact lt_irrefl _ hlt

theorem IsAdaptedModel.exists_scale_valuation_one {b : Valuation Ω ℝ≥0} {M : GaussianRayAgreement Ω F S} (h : IsAdaptedModel X b M) (i : S.ι)
    {a : F} (ha : a ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ M.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := h.group i a
  have hva : M.v i a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hva hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [h.toIsReductionModel.val_smul3, hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IsAdaptedModel.exists_scale_sup_eq_one {b : Valuation Ω ℝ≥0} {M : GaussianRayAgreement Ω F S} (h : IsAdaptedModel X b M)
    {a : F} (ha : a ≠ 0) (s : S.ι → F) (hs : ∃ j, s j ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ Finset.univ.sup (fun i => M.v i (c • a * s i)) = 1 := by
  obtain ⟨j, hj⟩ := hs
  haveI := S.pos
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.v i (a * s i)
  have hj' : M.v j (a * s j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero ha hj)
  have hpos : M.v i0 (a * s i0) ≠ 0 := by
    intro h0
    apply hj'
    refine le_antisymm ?_ zero_le
    have hle := Finset.le_sup (f := fun i => M.v i (a * s i)) (Finset.mem_univ j)
    rw [hiBound3] at hle
    exact hle.trans h0.le
  obtain ⟨c, hc⟩ := h.group i0 (a * s i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hpos hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  have e : (fun i => M.v i (c⁻¹ • a * s i)) = fun i => b c⁻¹ * M.v i (a * s i) := by
    funext i
    rw [smul_mul_assoc, h.toIsReductionModel.val_smul3]
  rw [e, ← NNReal.mul_finset_sup, hiBound3]
  beta_reduce
  rw [hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem IsAdaptedModel.order_independent_of_scale {t : Ω} (hC : FunctionFieldInputs) (hR : MeanValueAxioms L t) {b : NormalizedPlace L t} {M : GaussianRayAgreement Ω F S}
    (h : IsAdaptedModel X b.1 M) (i : S.ι) (P : Place5 L (S.K i)) {a : F} {c c' : Ω}
    (hc : M.v i (c • a) = 1) (hc' : M.v i (c' • a) = 1) :
    P.order3 (M.red i (c • a)) = P.order3 (M.red i (c' • a)) := by
  have hV := h.toIsReductionModel
  have hf : M.v i (c • a) ≤ 1 := hc.le
  have k1_2 := hc
  have k2 := hc'
  rw [hV.val_smul3] at k1_2 k2
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at k1_2
    exact zero_ne_one k1_2
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hva : M.v i a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at k1_2
    exact zero_ne_one k1_2
  have hbSq : b.1 c = b.1 c' := mul_right_cancel₀ hva (k1_2.trans k2.symm)
  have hbe : b.1 (c' / c) = 1 := by rw [map_div₀, ← hbSq, div_self hbc]
  obtain ⟨e0, he0⟩ := hR.residue b (c' / c) hbe.le
  have hE0Ne : e0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hbe] at he0
    exact lt_irrefl _ he0
  have hOff2 : c' • a = (c' / c) • (c • a) := by rw [smul_smul, div_mul_cancel₀ c' hc0]
  rw [hOff2, Algebra.smul_def (c' / c), hV.addLe i _ _ (by rw [hV.ext, hbe]) hf,
    hV.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 e0) he0, P.order_const_mul hC.existence3 hC.valZero hE0Ne]

end Specialisation2

end ArithmeticCore.ValuedFunctionFields
