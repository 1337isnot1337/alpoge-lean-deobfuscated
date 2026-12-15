/- Reading edition
Converts coefficient lists into polynomials over the rational algebraic closure, builds a
computable root finder via integer-point factorizations, characterizes bounded algebraic
elements by integer coefficient lists, and identifies generated subfields by ring
automorphisms.
-/

import P.AdditionalResults.C.ComputableAlgebraicNumbersAndPadicFormulas

namespace Computable2.ComputableAlg

open tailComplementSum Polynomial

theorem list_sum_range_eq_finset_sum {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

noncomputable def ev (f : List AlgNumbers) (z : AlgNumbers) : AlgNumbers :=
  ((List.range f.length).map fun i => f.getD i 0 * z ^ i).sum

noncomputable def polyOfList {R : Type} [Semiring R] (f : List R) : R[X] :=
  ∑ i ∈ Finset.range f.length, monomial i (f.getD i 0)

theorem coeff_polyOfList {R : Type} [Semiring R] (f : List R) (i : ℕ) : (polyOfList f).coeff i = f.getD i 0 := by
  simp only [polyOfList, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]

theorem list_poly_natDegree_le {R : Type} [Semiring R] (f : List R) : (polyOfList f).natDegree ≤ f.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [coeff_polyOfList, List.getD_eq_default _ _ (by omega)]

theorem polyOfList_ne_zero_iff {R : Type} [Semiring R] {f : List R} : polyOfList f ≠ 0 ↔ ∃ a ∈ f, a ≠ 0 := by
  rw [← not_iff_not, not_not]
  push Not
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [← List.getD_eq_getElem _ 0 hi, ← coeff_polyOfList, h, coeff_zero]
  · intro h
    ext i
    rw [coeff_polyOfList, coeff_zero]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]

theorem eval_polyOfList (f : List AlgNumbers) (z : AlgNumbers) : (polyOfList f).eval z = ev f z := by
  simp only [polyOfList, ev, eval_finsetSum, eval_monomial, list_sum_range_eq_finset_sum]

theorem eval_mul_prod_linear_factors (c : AlgNumbers) (L : List AlgNumbers) (z : AlgNumbers) :
    (C c * (L.map fun w => X - C w).prod).eval z = c * (L.map fun w => z - w).prod := by
  simp [eval_list_prod, Function.comp_def]

theorem mem_list_iff_ev_eq_zero_of_agree {f L : List AlgNumbers} {c : AlgNumbers} (hc : c ≠ 0) (hL : L.length ≤ f.length)
    (h : ∀ i ∈ List.range (f.length + 1), ev f i = c * (L.map fun w => (i : AlgNumbers) - w).prod)
    (z : AlgNumbers) : z ∈ L ↔ ev f z = 0 := by
  have hd : (C c * (L.map fun w => X - C w).prod).natDegree ≤ f.length := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans (le_trans ?_ hL))
    simp [Function.comp_def]
  have : polyOfList f = C c * (L.map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (f.length + 1))
      (v := fun i : ℕ => (i : AlgNumbers)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (polyOfList f) (C c * (L.map fun w => X - C w).prod)
      have := list_poly_natDegree_le f
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [eval_polyOfList, eval_mul_prod_linear_factors]
      exact h i (by simpa using hi)
  rw [← eval_polyOfList, this, eval_mul_prod_linear_factors]
  simp only [mul_eq_zero, hc, false_or, List.prod_eq_zero_iff, List.mem_map, sub_eq_zero]
  simp

theorem exists_root_factorization_on_range {f : List AlgNumbers} (hf : ∃ a ∈ f, a ≠ 0) : ∃ x : AlgNumbers × List AlgNumbers, x.1 ≠ 0 ∧
    x.2.length ≤ f.length ∧
    ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : AlgNumbers) - w).prod := by
  have h0 := polyOfList_ne_zero_iff.2 hf
  refine ⟨((polyOfList f).leadingCoeff, (polyOfList f).roots.toList), leadingCoeff_ne_zero.2 h0, ?_, fun i _ => ?_⟩
  · have := card_roots' (polyOfList f)
    have := list_poly_natDegree_le f
    simp only [Multiset.length_toList]
    omega
  · rw [← eval_polyOfList, (IsAlgClosed.splits (polyOfList f)).eval_eq_prod_roots]
    simp

variable [Primcodable AlgNumbers]

@[fun_prop] theorem computable_ev [ComputableArith] {A : Type} [Primcodable A] {f : A → List AlgNumbers} {z : A → AlgNumbers}
    (hf : Computable f) (hz : Computable z) : Computable fun a => ev (f a) (z a) := by
  unfold ev
  fun_prop

theorem exists_computable_roots [ComputableArith] : ∃ R : List AlgNumbers → List AlgNumbers, Computable R ∧
    ∀ f, (∃ a ∈ f, a ≠ 0) → ∀ z, z ∈ R f ↔ ev f z = 0 := by
  obtain ⟨F, h1, h2⟩ := exists_computable_choice (r := fun (f : List AlgNumbers) (x : AlgNumbers × List AlgNumbers) =>
      (∃ a ∈ f, a ≠ 0) → x.1 ≠ 0 ∧ x.2.length ≤ f.length ∧
      ∀ i ∈ List.range (f.length + 1), ev f i = x.1 * (x.2.map fun w => (i : AlgNumbers) - w).prod)
    (pred_imp (pred_exists_mem_list (r := fun _ (a : AlgNumbers) => a ≠ 0) (pred_eq (by fun_prop) (by fun_prop)).not (by fun_prop))
      (pred_and (pred_eq (by fun_prop) (by fun_prop)).not (pred_and (computablePred_nat_le (by fun_prop) (by fun_prop))
        (pred_forall_mem_list (r := fun (y : List AlgNumbers × AlgNumbers × List AlgNumbers) (i : ℕ) =>
            ev y.1 i = y.2.1 * (y.2.2.map fun w => (i : AlgNumbers) - w).prod)
          (pred_eq (by fun_prop) (by fun_prop)) (computable_list_range4 (f := fun y : List AlgNumbers × AlgNumbers × List AlgNumbers => y.1.length + 1) (by fun_prop))))))
    fun f => by
      by_cases hf : ∃ a ∈ f, a ≠ 0
      · obtain ⟨x, hx⟩ := exists_root_factorization_on_range hf
        exact ⟨x, fun _ => hx⟩
      · exact ⟨(0, []), fun h => (hf h).elim⟩
  exact ⟨fun f => (F f).2, by fun_prop, fun f hf =>
    mem_list_iff_ev_eq_zero_of_agree (h2 f hf).1 (h2 f hf).2.1 (h2 f hf).2.2⟩

omit [Primcodable AlgNumbers] in
theorem aeval_polyOfList_eq_ev (f : List ℤ) (z : AlgNumbers) : aeval z (polyOfList f) = ev (f.map fun a : ℤ => (a : AlgNumbers)) z := by
  simp only [polyOfList, ev, map_sum, aeval_monomial, list_sum_range_eq_finset_sum, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp [this]

omit [Primcodable AlgNumbers] in
theorem mem_bounded_alg_iff_exists_coeffs {b : ℕ} {z : AlgNumbers} : z ∈ boundedAlgebraics2 b ↔ ∃ f ∈ listsOfLength (ThetaCompatible.symmetricIntRange b) (b + 1),
    (∃ a ∈ f, a ≠ 0) ∧ ev (f.map fun a : ℤ => (a : AlgNumbers)) z = 0 := by
  constructor
  · rintro ⟨g, h0, h1, h2, h3⟩
    have hg : polyOfList ((List.range (b + 1)).map g.coeff) = g := by
      ext i
      rw [coeff_polyOfList]
      by_cases hi : i < b + 1
      · simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨(List.range (b + 1)).map g.coeff, mem_listsOfLength_iff.2 ⟨by simp, ?_⟩,
      polyOfList_ne_zero_iff.1 (by rwa [hg]), by rw [← aeval_polyOfList_eq_ev, hg, h3]⟩
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact ThetaCompatible.mem_symmetric_int_range_iff.2 (h2 i)
  · rintro ⟨f, hf, h0, h3⟩
    obtain ⟨h1, h2⟩ := mem_listsOfLength_iff.1 hf
    refine ⟨polyOfList f, polyOfList_ne_zero_iff.2 h0, (list_poly_natDegree_le f).trans (by omega), fun i => ?_,
      by rw [aeval_polyOfList_eq_ev, h3]⟩
    rw [coeff_polyOfList]
    by_cases hi : i < f.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact ThetaCompatible.mem_symmetric_int_range_iff.1 (h2 _ (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
      simp

omit [Primcodable AlgNumbers] in
theorem exists_bounded_witness (z : AlgNumbers) : ∃ b, z ∈ boundedAlgebraics2 b := by
  have h : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨g.natDegree + ∑ i ∈ g.support, (g.coeff i).natAbs, g, h0, by omega, fun i => ?_, h1⟩
  by_cases hi : i ∈ g.support
  · exact (Finset.single_le_sum (f := fun i => (g.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      hi).trans (Nat.le_add_left _ _)
  · simp [notMem_support_iff.1 hi]

omit [Primcodable AlgNumbers] in
theorem exists_bounded_alg_for_list (xs : List AlgNumbers) : ∃ b, ∀ z ∈ xs, z ∈ boundedAlgebraics2 b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := exists_bounded_witness x
    refine ⟨max b b', fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact shortAlgebraic_mono (le_max_right _ _) hb'
    · exact shortAlgebraic_mono (le_max_left _ _) (hb z hz)

omit [Primcodable AlgNumbers] in
theorem map_append_eq_append_iff (g : AlgNumbers → AlgNumbers) (fixed xs target7 : List AlgNumbers) :
    (fixed ++ xs).map g = fixed ++ target7 ↔ (∀ z ∈ fixed, g z = z) ∧ xs.map g = target7 := by
  rw [List.map_append]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨by simpa using (List.map_inj_left (g := id)).1 (by simpa using h1), h2⟩
  · rintro ⟨h1, rfl⟩
    rw [(List.map_inj_left (g := id)).2 h1, List.map_id]

omit [Primcodable AlgNumbers] in
theorem mem_gen_iff_fixed_by_aut {α z : AlgNumbers} : z ∈ gen α ↔ ∀ g : RingAut AlgNumbers, g α = α → g z = z := by
  refine ⟨fun h g hg => mem_fixingGroup_gen_iff.2 hg z h, fun h => ?_⟩
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  rw [← InfiniteGalois.fixedField_fixingSubgroup (gen α), IntermediateField.mem_fixedField_iff]
  intro g hg
  exact h g.toRingEquiv ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg α
    (IntermediateField.mem_adjoin_simple_self ℚ α))

end Computable2.ComputableAlg
