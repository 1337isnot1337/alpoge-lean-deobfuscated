/- Reading edition
Computes positive and negative divisor parts, relates local ramification orders of a
transcendental generator to zero and pole divisors over a finite value set, and evaluates
the derivation divisor sum over the preimage places.
-/

import P.Arithmetic.P.PlaceOrderOfDerivations

noncomputable section
namespace ArithmeticCore.Pipeline.FiberRamificationSum
open coordinateData.V IntermediateField Module

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem pos_part_apply (D : Divisor3 k F) (P : Place2 k F) : D⁺ P = max (D P) 0 := by
  show (D ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem neg_part_apply2 (D : Divisor3 k F) (P : Place2 k F) : D⁻ P = max (-D P) 0 := by
  show ((-D) ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem ord_sub_const_of_one_lt_val {x : F} {P : Place2 k F} (h : 1 < P.1 x) (a : k) : P.ord2 (x - algebraMap k F a) = P.ord2 x := by
  have c : P.1 (-algebraMap k F a) < P.1 x := by rw [Valuation.map_neg]; exact (valuation_constant_le_one P a).trans_lt h
  simp only [Place2.ord2, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ c]

omit [CharZero k] in
theorem ord_sub_const_eq_zero_of_ev_ne {x : F} {P : Place2 k F} (h : P.1 x ≤ 1) {a : k} (ha : P.ev x ≠ a) :
    P.ord2 (x - algebraMap k F a) = 0 := by
  have e : x - algebraMap k F a = (x - algebraMap k F (P.ev x)) + algebraMap k F (P.ev x - a) := by
    rw [map_sub]; ring
  have one : P.1 (algebraMap k F (P.ev x - a)) = 1 := P.2.2 _ (sub_ne_zero.2 ha)
  have lt : P.1 (x - algebraMap k F (P.ev x)) < P.1 (algebraMap k F (P.ev x - a)) := by rw [one]; exact P.valuation_sub_ev_lt_one h
  rw [Place2.ord2, e, Valuation.map_add_eq_of_lt_right _ lt, one]
  simp

omit [CharZero k] in
theorem local_order_pos_of_le_one {x : F} (tr : Transcendental k x) {P : Place2 k F} (h : P.1 x ≤ 1) : 0 < orderAtValue x P := by
  have hSubNe : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
    tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
  exact (P.order_pos_iff_valuation_lt_one hSubNe).2 (P.valuation_sub_ev_lt_one h)

omit [CharZero k] in
theorem local_order_eq_sum_zero_sub_pole {x : F} (tr : Transcendental k x) (T : Finset k) (P : Place2 k F) (hP : 1 < P.1 x ∨ P.ev x ∈ T) :
    orderAtValue x P = ∑ a ∈ T, (principalDivisorOfFunction k (x - algebraMap k F a))⁺ P - (principalDivisorOfFunction k x)⁻ P := by
  simp only [pos_part_apply, neg_part_apply2, principal_divisor_apply]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have hT : P.ev x ∈ T := hP.resolve_left (not_lt.2 h)
    rw [Finset.sum_eq_single (P.ev x) (fun b _ hb => by rw [ord_sub_const_eq_zero_of_ev_ne h (Ne.symm hb)]; simp)
      (fun h' => absurd hT h')]
    have h1 : 0 ≤ P.ord2 x := (P.order_nonneg_iff_valuation_le_one2 x).2 h
    have h2 := local_order_pos_of_le_one tr h
    rw [orderAtValue] at h2 ⊢
    rw [max_eq_left h2.le, max_eq_right (by omega)]
    ring
  · have h1 : P.ord2 x < 0 := lt_of_not_ge fun c => (not_le.2 h) ((P.order_nonneg_iff_valuation_le_one2 x).1 c)
    rw [Finset.sum_eq_zero (fun b _ => by rw [ord_sub_const_of_one_lt_val h]; exact max_eq_right h1.le), orderAtValue, P.ev_eq_zero_of_one_lt h,
      map_zero, sub_zero, max_eq_left (by omega)]
    ring

omit [CharZero k] in
theorem zero_divisor_support_subset {x : F} (T : Finset k) (A : Finset (Place2 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T)
    {a : k} (ha : a ∈ T) : (principalDivisorOfFunction k (x - algebraMap k F a))⁺.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, pos_part_apply, principal_divisor_apply, ord_sub_const_eq_zero_of_ev_ne c.1 (fun e => c.2 (e ▸ ha))] at hP
  simp at hP

omit [CharZero k] in
theorem pole_divisor_support_subset {x : F} (T : Finset k) (A : Finset (Place2 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    (principalDivisorOfFunction k x)⁻.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, neg_part_apply2, principal_divisor_apply, max_eq_right (by linarith [(P.order_nonneg_iff_valuation_le_one2 x).2 c.1])] at hP
  exact hP rfl

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem totalDegree_le2 {D : Divisor3 k F} {A : Finset (Place2 k F)} (h : D.support ⊆ A) : D.degree = ∑ P ∈ A, D P :=
  (Finsupp.degree_apply D).trans (Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.1 hP)

omit [IsAlgClosed k] [CharZero k] [hasGraphSizeBound k F] in
theorem adjoin_simple_sub_algebra_map (x : F) (a : k) : k⟮x - algebraMap k F a⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self k (x - algebraMap k F a))
      (IntermediateField.algebraMap_mem k⟮x - algebraMap k F a⟯ a)
    rwa [sub_add_cancel] at this

theorem sum_derivation_divisor_over_fiber {x : F} (tr : Transcendental k x) {d : Derivation k F F} (hd : d ≠ 0) (hx : d x = 1) {C : Divisor3 k F}
    (hC : IsDerivationDivisor d C) (T : Finset k) (A : Finset (Place2 k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    ∑ P ∈ A, C P = finrank k⟮x⟯ F * ((T.card : ℤ) - 1) - A.card := by
  have hTranscendental : ∀ a : k, Transcendental k (x - algebraMap k F a) := fun a c =>
    tr (by simpa using c.add (isAlgebraic_algebraMap (R := k) (A := F) a))
  have e1 : ∑ P ∈ A, C P = ∑ P ∈ A, (orderAtValue x P - 1) := Finset.sum_congr rfl fun P _ => canonical_divisor_eq_order_sub_one hd hx tr hC P
  have e2 : ∑ P ∈ A, orderAtValue x P = ∑ P ∈ A, (∑ a ∈ T, (principalDivisorOfFunction k (x - algebraMap k F a))⁺ P - (principalDivisorOfFunction k x)⁻ P) :=
    Finset.sum_congr rfl fun P hP => local_order_eq_sum_zero_sub_pole tr T P ((hA P).1 hP)
  have hPoleSum : ∀ a ∈ T, ∑ P ∈ A, (principalDivisorOfFunction k (x - algebraMap k F a))⁺ P = finrank k⟮x⟯ F := fun a ha => by
    rw [← totalDegree_le2 (zero_divisor_support_subset T A hA ha), degree_zero_divisor_eq_finrank (hTranscendental a), adjoin_simple_sub_algebra_map]
  have hZeroSum : ∑ P ∈ A, (principalDivisorOfFunction k x)⁻ P = finrank k⟮x⟯ F := by rw [← totalDegree_le2 (pole_divisor_support_subset T A hA), degree_pole_divisor_eq_finrank tr]
  rw [e1, Finset.sum_sub_distrib, e2, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl hPoleSum, hZeroSum]
  simp
  ring

end ArithmeticCore.Pipeline.FiberRamificationSum
