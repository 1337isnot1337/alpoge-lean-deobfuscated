/- Reading edition
Counts lengths of retracted words by summing edge memberships over invariant vertex sets,
and computes the word weight of retracted powers of the ordered generator product as a
telescoping length sum.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

open ArithmeticCore.MilnorWood2.Order

namespace ArithmeticCore.MilnorWood2.Monodromy

private theorem edgeSwap_of_not_mem {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) (h : v ∉ e) :
    edgeSwap e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [edgeSwap, Sym2.lift_mk]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private theorem edgeSwap_involutive {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) : edgeSwap e (edgeSwap e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [edgeSwap, Sym2.lift_mk]

private theorem walk_length_cons {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (v : V) (i : Fin d)
    (l : List (Fin d)) : (walkTrace ε v (i :: l)).2.length =
      (if v ∈ ε i then 1 else 0) + (walkTrace ε (edgeSwap (ε i) v) l).2.length := by
  by_cases h : v ∈ ε i
  · simp [walkTrace, h, Nat.add_comm]
  · simp [walkTrace, h, edgeSwap_of_not_mem _ _ h]

private theorem walkTrace_sublist2 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) :
    ∀ (l : List (Fin d)) (v : V), (walkTrace ε v l).2.Sublist l
  | [], v => by simp [walkTrace]
  | i :: l, v => by
    by_cases h : v ∈ ε i
    · simp only [walkTrace, h, ite_true]
      exact (walkTrace_sublist2 ε l _).cons_cons i
    · simp only [walkTrace, h, ite_false]
      exact (walkTrace_sublist2 ε l v).cons i

private theorem sum_walk_length_eq {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (A : Finset V) :
    ∀ l : List (Fin d), (∀ i ∈ l, ∀ v ∈ A, edgeSwap (ε i) v ∈ A) →
      ∑ v ∈ A, (walkTrace ε v l).2.length = (l.map fun i => Finset.card {v ∈ A | v ∈ ε i}).sum
  | [], _ => by simp [walkTrace]
  | i :: l, hA => by
    have hl : ∀ j ∈ l, ∀ v ∈ A, edgeSwap (ε j) v ∈ A := fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hi : ∀ v ∈ A, edgeSwap (ε i) v ∈ A := hA i List.mem_cons_self
    have hsum : ∑ v ∈ A, (walkTrace ε (edgeSwap (ε i) v) l).2.length = ∑ v ∈ A, (walkTrace ε v l).2.length :=
      Finset.sum_nbij' (fun v => edgeSwap (ε i) v) (fun v => edgeSwap (ε i) v) hi hi
        (fun v _ => edgeSwap_involutive _ v) (fun v _ => edgeSwap_involutive _ v) (fun _ _ => rfl)
    simp only [walk_length_cons, Finset.sum_add_distrib, hsum, sum_walk_length_eq ε A l hl, List.map_cons,
      List.sum_cons, Finset.sum_boole, Nat.cast_id]

private theorem card_edge_mem_invariant {V : Type} [DecidableEq V] (e : Sym2 V) (he : ¬e.IsDiag) (A : Finset V)
    (hA : ∀ v ∈ A, edgeSwap e v ∈ A) :
    Finset.card {v ∈ A | v ∈ e} = if ∃ v ∈ A, v ∈ e then 2 else 0 := by
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mk_isDiag_iff] at he
    have hp : p ∈ A → q ∈ A := fun h => by simpa [edgeSwap, Sym2.lift_mk] using hA p h
    have hq : q ∈ A → p ∈ A := fun h => by simpa [edgeSwap, Sym2.lift_mk] using hA q h
    split_ifs with h
    · obtain ⟨v, hWitness, hvSpec⟩ := h
      have hpMemA : p ∈ A := by
        rcases Sym2.mem_iff.1 hvSpec with rfl | rfl
        · exact hWitness
        · exact hq hWitness
      have : ({v ∈ A | v ∈ s(p, q)} : Finset V) = {p, q} := by
        ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨hpMemA, Or.inl rfl⟩
          · exact ⟨hp hpMemA, Or.inr rfl⟩
      rw [this, Finset.card_pair he]
    · simp only [not_exists, not_and] at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v hWitness => h v hWitness

private theorem normalFormWord_wordProd {d : ℕ} (normalForm : UniqueNormalization) (l : List (Fin d)) (hl : IsReducedWord l) : normalFormWord (wordProduct2 l) = l := by
  have hex : ∃ l', IsReducedWord l' ∧ wordProduct2 l' = wordProduct2 l := ⟨l, hl, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact (normalForm d (wordProduct2 l)).unique hspec ⟨hl, rfl⟩

private theorem sum_filter_finRange {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ S)).map f).sum = ∑ i ∈ S, f i := by
  have key : ∀ l : List (Fin n),
      ((l.filter (· ∈ S)).map f).sum = (l.map fun i => if i ∈ S then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a ∈ S <;> simp [h, ih]
  rw [key, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]


private theorem normalForm_coxeter (normalForm : UniqueNormalization) {d : ℕ} (S : Finset (Fin d)) :
    normalFormWord (subsetWord S) = (List.finRange d).filter (· ∈ S) :=
  normalFormWord_wordProd normalForm _ ((((List.pairwise_lt_finRange _).filter _).imp ne_of_lt).isChain)

private theorem weight_sorted_eq_length_pred {d : ℕ} :
    ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → wordWeight l = l.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [wordWeight]
  | a :: b :: l, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have hSignOne : exists_power_series_correction (some a) (some b) = 1 :=
      Int.sign_eq_one_of_pos (by have : (a : ℕ) < b := hab; omega)
    rw [wordWeight, hSignOne, weight_sorted_eq_length_pred (b :: l) hl.of_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons]
    push_cast
    ring

private theorem weight_retract_coxeter (normalForm : UniqueNormalization) (branch : ReducedWordWeightProperties) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (h : exists_conjugating ε v (subsetWord S) ≠ 1) :
    reducedWordWeight (exists_conjugating ε v (subsetWord S)) = ((normalFormWord (exists_conjugating ε v (subsetWord S))).length : ℤ) - 1 := by
  have hSorted2 : ((walkTrace ε v ((List.finRange d).filter (· ∈ S))).2).Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter _).sublist (walkTrace_sublist2 ε _ v)
  have hDzEq : exists_conjugating ε v (subsetWord S) = wordProduct2 (walkTrace ε v ((List.finRange d).filter (· ∈ S))).2 := by
    rw [exists_conjugating, normalForm_coxeter normalForm]
  have hNonzero : (walkTrace ε v ((List.finRange d).filter (· ∈ S))).2 ≠ [] := by
    intro h0
    exact h (by rw [hDzEq, h0]; rfl)
  rw [hDzEq, normalFormWord_wordProd normalForm _ (hSorted2.imp ne_of_lt).isChain, (branch d).1 _ (hSorted2.imp ne_of_lt).isChain]
  exact weight_sorted_eq_length_pred _ hSorted2 hNonzero

private theorem coxeterElement_mem_parabolic2 {d : ℕ} (S : Finset (Fin d)) : subsetWord S ∈ sub2 S := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem retract_pow_eq_one_of_act (hNormal2 : wordActionLaws) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (g : Order.InvolutionGroup (d + 2)) (v : V) (j : ℕ)
    (h : exists_conjugating ε (walkEndpoint ε v g) (g ^ j) = 1) : exists_conjugating ε v (g ^ j) = 1 := by
  have hW := hNormal2 d V ε
  have hmul : ∀ u a b, walkEndpoint ε u (a * b) = walkEndpoint ε (walkEndpoint ε u a) b ∧
      exists_conjugating ε u (a * b) = exists_conjugating ε u a * exists_conjugating ε (walkEndpoint ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  have hInvCancel : ∀ u, walkEndpoint ε (walkEndpoint ε u g) g⁻¹ = u := fun u => by
    rw [← (hmul u g g⁻¹).1, mul_inv_cancel, (hW u).2.1]
  have hfix : walkEndpoint ε (walkEndpoint ε v g) (g ^ j) = walkEndpoint ε v g := by
    rw [← ((hW _).2.2.2.2 (g ^ j)).2.1, h, (hW _).2.1]
  have hSquareStep : walkEndpoint ε (walkEndpoint ε v (g ^ j)) g = walkEndpoint ε v g := by
    rw [← (hmul v (g ^ j) g).1, ← pow_succ, pow_succ', (hmul v g (g ^ j)).1, hfix]
  have hWitness : walkEndpoint ε v (g ^ j) = v := by
    rw [← hInvCancel (walkEndpoint ε v (g ^ j)), hSquareStep, hInvCancel]
  have h1 : exists_conjugating ε v (g ^ (j + 1)) = exists_conjugating ε v g := by
    rw [pow_succ', (hmul v g (g ^ j)).2, h, mul_one]
  have h2 : exists_conjugating ε v (g ^ (j + 1)) = exists_conjugating ε v (g ^ j) * exists_conjugating ε v g := by
    rw [pow_succ, (hmul v (g ^ j) g).2, hWitness]
  exact mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)

private theorem weight_retract_coxeter_pow (normalForm : UniqueNormalization) (branch : ReducedWordWeightProperties) (hNormal2 : wordActionLaws) (least : StepWeightPositivity)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (n : ℕ) : ∀ v : V, (∀ j ∈ Set.Icc 1 (n + 1), exists_conjugating ε v (subsetWord S ^ j) ≠ 1) →
      reducedWordWeight (exists_conjugating ε v (subsetWord S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
        ((normalFormWord (exists_conjugating ε (walkEndpoint ε v (subsetWord S ^ j)) (subsetWord S))).length : ℤ) - 2 * n - 1 := by
  have hW := hNormal2 d V ε
  have hmul : ∀ u a b, walkEndpoint ε u (a * b) = walkEndpoint ε (walkEndpoint ε u a) b ∧
      exists_conjugating ε u (a * b) = exists_conjugating ε u a * exists_conjugating ε (walkEndpoint ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  induction n with
  | zero =>
    intro v hNonzero
    have h1 := hNonzero 1 ⟨le_rfl, le_rfl⟩
    rw [pow_one] at h1
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, (hW v).2.1, CharP.cast_eq_zero,
      mul_zero, sub_zero]
    exact weight_retract_coxeter normalForm branch ε S v h1
  | succ n ih =>
    intro v hNonzero
    set c := subsetWord S with hc
    set w := walkEndpoint ε v c with hw
    have hne' : ∀ j ∈ Set.Icc 1 (n + 1), exists_conjugating ε w (c ^ j) ≠ 1 := fun j hj h0 =>
      hNonzero j ⟨hj.1, by have := hj.2; omega⟩ (retract_pow_eq_one_of_act hNormal2 ε c v j h0)
    have hP : exists_conjugating ε v (c ^ (n + 1 + 1)) = exists_conjugating ε v c * exists_conjugating ε w (c ^ (n + 1)) := by
      rw [pow_succ' c (n + 1), (hmul v c _).2]
    have hneq : exists_conjugating ε v (c ^ (n + 1 + 1)) ≠ exists_conjugating ε v c := by
      intro h
      rw [hP] at h
      exact hNonzero (n + 1) ⟨by omega, by omega⟩
        (retract_pow_eq_one_of_act hNormal2 ε c v (n + 1) (mul_left_cancel (h.trans (mul_one _).symm)))
    have hl := least d V ε S v (c ^ (n + 1 + 1)) (Subgroup.pow_mem _ (coxeterElement_mem_parabolic2 S) _)
      (hNonzero (n + 1 + 1) ⟨by omega, le_rfl⟩) hneq
    rw [weightDefect, hP, inv_mul_cancel_left] at hl
    have h1 := hNonzero 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at h1
    have hbase := weight_retract_coxeter normalForm branch ε S v h1
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), ((normalFormWord (exists_conjugating ε (walkEndpoint ε v (c ^ j)) c)).length : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((normalFormWord (exists_conjugating ε (walkEndpoint ε w (c ^ j)) c)).length : ℤ) +
          ((normalFormWord (exists_conjugating ε v c)).length : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, (hW v).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', (hmul v c _).1]
    rw [hP, hsum]
    have := ih w hne'
    push_cast
    linarith

private theorem sum_retract_coxeter_length (normalForm : UniqueNormalization) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (hε : ∀ i, ¬(ε i).IsDiag) (A : Finset V)
    (hA : ∀ i ∈ S, ∀ v ∈ A, edgeSwap (ε i) v ∈ A) :
    ∑ v ∈ A, (normalFormWord (exists_conjugating ε v (subsetWord S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i} := by
  set L := (List.finRange (d + 2)).filter (· ∈ S) with hL
  have hSorted : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hNormalForm : normalFormWord (subsetWord S) = L := normalFormWord_wordProd normalForm L (hSorted.imp ne_of_lt).isChain
  have hDzList : ∀ v, normalFormWord (exists_conjugating ε v (subsetWord S)) = (walkTrace ε v L).2 := fun v => by
    rw [exists_conjugating, hNormalForm]
    exact normalFormWord_wordProd normalForm _ (((hSorted.sublist (walkTrace_sublist2 ε L v)).imp ne_of_lt).isChain)
  have hReflectMem : ∀ i ∈ L, ∀ v ∈ A, edgeSwap (ε i) v ∈ A := fun i hi => hA i (by simpa [hL] using hi)
  simp only [hDzList]
  rw [sum_walk_length_eq ε A L hReflectMem, hL, sum_filter_finRange,
    Finset.sum_congr rfl fun i _ => card_edge_mem_invariant (ε i) (hε i) A (hA i ‹_›)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem coxeter_weight_formula : leastDefectImpliesTraceLengths := by
  intro normalForm branch hNormal2 least d V _ _ ε S
  exact ⟨fun v n hNonzero => weight_retract_coxeter_pow normalForm branch hNormal2 least ε S n v hNonzero,
    fun hε A hA => sum_retract_coxeter_length normalForm ε S hε A hA⟩

end ArithmeticCore.MilnorWood2.Monodromy
