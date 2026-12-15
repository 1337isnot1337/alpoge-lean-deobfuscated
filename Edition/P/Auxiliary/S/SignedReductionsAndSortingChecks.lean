/- Reading edition
Uses cancellation under involutions to derive signed auxiliary sums for consistency checks
and constructs reductions for verifying rows sorted by selected binary keys.
-/

module

public import P.Auxiliary.A.ActivePairConsistencyAndInvolutions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J CodeBit Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype CodeBit] [Fintype Kv] {s s' : ℕ}
def signMatrix (u f : F) : LaurentPoly := if u = 1 then indicator2 (f = 1) else if f = 1 then -1 else 1
lemma involution_pair_cancel {α : Type} {P : α → Prop} {f : α → α} {W : α → LaurentPoly} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * indicator2 (P a) + W (f a) * indicator2 (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma weighted_sum_single_witness {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → LaurentPoly} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * indicator2 (p b) = indicator2 q := by
  simp only [h, ← indicator_mul, mul_left_comm (W _), sum_indicator_eq_mul_right, w, one_mul]
lemma exists_signed_consistency_reduction {k : ℕ} (hIndexJ : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → LaurentPoly)
    (r : J × ((Unit ⊕ CodeBit) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    hasSizeBound (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, IsSign (L x)) ∧ ∀ x : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F,
      pairConsistencyIndicator x = ∑ a, L (Sum.elim x a) * Deduction2 fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using hIndexJ)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], of_size_le (hasSizeBound.mul (prod_uniform fun j => hasSizeBound.val (.coord3 (.inr (j, .inr (false, 0))))
      (.coord3 (.inr (j, .inr (true, 0)))) (.coord3 (.inr (j, .inr (true, 0)))) fun u v _ => signMatrix 0 (u + v)) (indicator_forall fun j => indicator_and (indicator_forall fun t => atom_relation (.coord3 (.inr (j, .inl t)))
      (.coord3 (.inl (j, .inl (.inl true)))) (.coord3 (.inl (j, .inr t))) fun u a v => u = a * v) (indicator_forall fun t : Bool × _ =>
      atom_relation (.coord3 (.inr (j, .inr t))) (.coord3 (.inl (j, .inl (.inl true)))) (.coord3 (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (IsSign.abelianProd fun _ => by unfold signMatrix; witt_simp).mul (IsSign.indicator2 _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, Deduction2, mul_assoc, indicator_mul, pairConsistencyIndicator, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have isAscending : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => zmod2_eq_zero_or_one (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, sameActiveKey c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (weighted_sum_single_witness (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, signMatrix]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : sameActiveKey c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, sameActiveKey c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (isAscending _ _).1 (hμ j o).2; grind))
      · have := mt (isAscending _ _).1 (hμ i o).2; have := mt (isAscending _ _).1 (mt (u i j p) (Ne.symm n))
        exact (isAscending _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : sameActiveKey c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, routing_lower_bound, routing_index_count_le_two_pow_T⟩ := h1 i r
      rcases routing_index_count_le_two_pow_T j m with rfl | rfl
      · rfl
      have a1 := (routing_index_count_le_two_pow_T _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (routing_index_count_le_two_pow_T (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (isAscending _ _).1 routing_lower_bound
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [boolIndicator_of_false fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => indicator2 (sameActiveKey c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have hInvol : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (involution_pair_cancel hInvol ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, sameActiveKey, one_le_I_two] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) hInvol).symm
  swap
  · have u : ∀ j, sameActiveKey c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [alpha_add_three_le_two_pow_I_two j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨one_le_I_two, one_le_I_two, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases zmod2_eq_zero_or_one (a (i, .inr (false, 0))) with p | p <;>
      rcases zmod2_eq_zero_or_one (a (i, .inr (true, 0))) with q | q <;> simp [p, q, signMatrix, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, sameActiveKey, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact boolIndicator_of_false fun p => by have := (isAscending _ _).2 (alpha_add_three_le_two_pow_I_two j p.1); grind
  · simp only [Pi.add_apply, δ, sameActiveKey, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma exists_consistency_reduction {k : ℕ} (hIndexJ : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → LaurentPoly)
    (r : J × ((Unit ⊕ CodeBit) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    hasSizeBound (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F,
      pairConsistencyIndicator x = ∑ a, L (Sum.elim x a) * Deduction2 fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := exists_signed_consistency_reduction hIndexJ
  ⟨A, i, L, r, h1, h2, h3⟩

lemma deduction_cost_bound {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    hasSizeBound (1000 * card J * (card CodeBit + card Kv + 1) * (σ + 1) ^ 2) (Deduction2 (J := J) (CodeBit := CodeBit) (Kv := Kv)) :=
  congr_fun2 (consistency_rule _ J CodeBit Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .coord3 _)
    fun _ _ => .coord3 _) fun x => by simp only [Deduction2, funext_iff]
variable {N k τ v b : ℕ}
lemma flagged_consistency_cost_bound (hIndexJ : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card CodeBit + card Kv + 2 * k + 4 ≤ b) :
    hasSizeBound (1002 * (N * b * (k + 1) ^ 2)) (pairConsistencyIndicator (J := J) (CodeBit := CodeBit) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := exists_consistency_reduction (J := J) (CodeBit := CodeBit) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul hIndexJ (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine congr_fun2 (of_size_le (sum_aux_vars (a2.mul (of_size_le (s' := 1000 * N * b * (k + 1) ^ 2) (reindex_vars (deduction_cost_bound (hIndexJ.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def sortedRowsIndicator {n h : ℕ} (equivC : Fin h → Kv) (z : Bool × Fin n × Kv → F) : LaurentPoly :=
  indicator2 (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => binaryEncode fun b => z (false, q, equivC b)) p, i))
lemma exists_signed_sort_reduction {n h : ℕ} (equivC : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → LaurentPoly)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, DependsOnOneCoord (r · i)) ∧
    hasSizeBound (n * (5 * (h + τ) + 3)) L ∧ (∀ x, IsSign (L x)) ∧
    ∀ z, sortedRowsIndicator (n := n + 1) equivC z = ∑ a, L (Sum.elim z a) * pairConsistencyIndicator (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (binaryDecode τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, of_size_le (indicator_forall fun p : Fin n => hasSizeBound.concat_binary_lt
    (fun b => .coord3 (.inl (true, p.castSucc, equivC b))) (fun b => .coord3 (.inl (true, p.succ, equivC b)))
    (fun b => .coord3 (.inr (p.castSucc, b))) fun b => .coord3 (.inr (p.succ, b))) (by simp), fun _ => IsSign.indicator2 _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .coord3 _ | exact .const _
  have hEncodeDecode : ∀ p : Fin (n + 1), binaryEncode (binaryDecode τ p) = p := fun p => binaryEncode_binaryDecode (p.2.trans_le hn)
  have hDecodeInj : ∀ p q : Fin (n + 1), (∀ t, binaryDecode τ p t = binaryDecode τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← hEncodeDecode, funext e, hEncodeDecode]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [sortedRowsIndicator, pairConsistencyIndicator, indicator_mul, Sum.elim_inl, Sum.elim_inr, hasOppositePairs, sameActiveKey, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (SignedSumProduct.Carry2.sum_indicator_eq_mul (fun y => binaryDecode τ (Tuple.sort (fun q => binaryEncode fun b => z (false, q, equivC b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = binaryDecode τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩ := h2 (true, p)
      exacts [⟨q, one_le_I_one, fun p' e => by simpa using one_le_Co (true, p') e⟩, absurd rfl three_le_two_pow_I_one]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, hEncodeDecode, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, hEncodeDecode] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [hDecodeInj, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [hDecodeInj, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [hDecodeInj, h2]
lemma exists_sort_reduction {n h : ℕ} (equivC : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → LaurentPoly)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, DependsOnOneCoord (r · i)) ∧
    hasSizeBound (n * (5 * (h + τ) + 3)) L ∧ ∀ z, sortedRowsIndicator (n := n + 1) equivC z = ∑ a, L (Sum.elim z a) * pairConsistencyIndicator (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := exists_signed_sort_reduction equivC hn
  ⟨L, r, h1, h2, h3⟩

end
end AuxiliaryTheory.SignedSumProduct
