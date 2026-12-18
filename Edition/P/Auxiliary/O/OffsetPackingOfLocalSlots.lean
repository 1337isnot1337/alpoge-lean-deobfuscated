/- Reading edition
Defines prefix-sum offsets that pack weighted indices into consecutive slots and proves
their disjointness and covering. Uses them to assemble shifted block operators into a
linked local expansion, with a guarding extension.
-/

module
public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteGroupSums

section FiniteWeights
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def agreeOff (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma offset_add_self_eq_sum_le (w : I → ℕ) (i : I) :
    agreeOff w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [agreeOff, hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · obtain rfl := (Fintype.equivFin I).injective h
    simp
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma offset_add_le_offset_of_lt (h : Fintype.equivFin I i < Fintype.equivFin I i') : agreeOff w i + w i ≤ agreeOff w i' := by
  rw [offset_add_self_eq_sum_le, agreeOff]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_lt h) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma offset_add_le_sum (w : I → ℕ) (i : I) : agreeOff w i + w i ≤ ∑ i, w i := by
  rw [offset_add_self_eq_sum_le]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

lemma eq_of_offset_add_eq (hk : k < w i) (hk' : k' < w i') (h : agreeOff w i + k = agreeOff w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := offset_add_le_offset_of_lt (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := offset_add_le_offset_of_lt (w := w) h'; omega

lemma exists_offset_add_eq (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ agreeOff w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨agreeOff w a.1 + a.2, by have := offset_add_le_sum w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : agreeOff w i + k = agreeOff w i' + k' := congrArg Fin.val h
    obtain rfl := eq_of_offset_add_eq k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end FiniteWeights

variable {𝓦 : LocalFunctionFamily} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def patchState (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma patchState_apply_slot {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : patchState en sl θ v (p, sl a) = θ a p := by
  simp [patchState, h, hi.extend_apply]

lemma sum_patchState_eq_indicator_sum {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → LaurentPoly) : ∑ θ : S → P → 𝓦.W, Φ (patchState en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, indicator2 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        indicator2 (GroundRelation en (fun _ => M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → patchState en sl θ v s = 0 := by
    intro θ v s hs
    unfold patchState
    split_ifs with hWitness
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hs ⟨hWitness, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, GroundRelation en (fun _ => M) (patchState en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [patchState_apply_slot hi θ ⟨false, rfl⟩, patchState_apply_slot hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (patchState en sl) (fun θ _ θ' _ h => ?_) (by simp [Set.MapsTo])
    (fun y _ hy => ?_) (fun θ _ => ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [patchState_apply_slot hi θ ⟨false, rfl⟩, patchState_apply_slot hi θ' ⟨false, rfl⟩] at this
  · by_contra hNonzero
    have h1 := of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hNonzero))
    have h2 := of_indicator_ne_zero (right_ne_zero_of_mul hNonzero)
    refine hy ⟨fun a p => y (en p true) (p, sl a), by simp, funext fun v => funext fun s => ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [patchState_apply_slot hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [bool_indicator_of_true (h0 θ), bool_indicator_of_true (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def boxCoord (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma boxCoord_val_of_lt {n : ℕ} (h : n < z) : (boxCoord z n : ℕ) = n := by
  simp [boxCoord, Nat.mod_eq_of_lt h]

def shiftedBlockOp (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → LaurentPoly) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : LaurentPoly :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, boxCoord z (o + q.2))) else 1

lemma shiftedBlockOp_admissible (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → LaurentPoly} (hA : ∀ v, 𝓦.FieldInequalityAt _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.FieldInequalityAt (Λ ⊕ P × Fin z) (shiftedBlockOp eg A on o v) := by
  unfold shiftedBlockOp
  split_ifs
  · exact LocalFunctionFamily.comp (hA v) _
  · exact 𝓦.constantLift 1 (.inr rfl)

lemma concat_gadget_of_blocks (eg : V → E → P) (hEndpoint3 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → LaurentPoly) (hA : ∀ i v, 𝓦.FieldInequalityAt _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (hMLe9 : M ≤ z) :
    HasLinkedLocalExpansion (card V * (card P * M + countSatisfying on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => shiftedBlockOp eg (A i) (on i) (agreeOff wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h => by rw [hw, ite_eq_left h]
  have hle : ∀ i, agreeOff wd i + wd i ≤ M := fun i => hM ▸ offset_add_le_sum wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => boxCoord z (agreeOff wd a.1.1 + a.2)
  have hSlEq : ∀ a, (sl a : ℕ) = agreeOff wd a.1.1 + a.2 := fun a => boxCoord_val_of_lt (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [hSlEq] at h
    obtain rfl : i = i' := Subtype.ext (eq_of_offset_add_eq (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [hSlEq]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := exists_offset_add_eq (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h => by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [hSlEq]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → shiftedBlockOp eg (A i) (on i) (agreeOff wd i) v w = 1 := fun _ _ _ hn => ite_eq_right hn
  refine ⟨fun v i => shiftedBlockOp_admissible eg (hA i) _ _ v, ?_, fun x => ?_⟩
  ·
    have hl : ∀ v, countSatisfying (fun s : P × Fin z => (∃ b, en s.1 b = v) ∧ s.2 < M) ≤ card P * M := fun v => by
      rw [count_prod2]
      calc _ ≤ ∑ p : P, countSatisfying (fun j : Fin z => (j : ℕ) < M) :=
            Finset.sum_le_sum fun p _ => count_mono2 fun j h => h.2
        _ = card P * M := by simp [count_eq_card_filter, Fin.card_filter_val_lt, min_eq_right hMLe9]
    have ho : ∀ v, countSatisfying (fun i => shiftedBlockOp eg (A i) (on i) (agreeOff wd i) v ≠ 1) ≤ countSatisfying on := fun v =>
      count_mono2 fun i h => by_contra fun hn => h (funext fun w => hoff i v w hn)
    calc _ ≤ ∑ v : V, (card P * M + countSatisfying on) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hl v) (ho v)
      _ = _ := by simp
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        shiftedBlockOp eg (A i) (on i) (agreeOff wd i) v (Sum.elim (x v) (patchState en sl θ v)) =
          A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [shiftedBlockOp, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact patchState_apply_slot hi θ (hEndpoint3 v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, indicator2 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, shiftedBlockOp eg (A i) (on i) (agreeOff wd i) v (Sum.elim (x v) (y v))) *
              indicator2 (GroundRelation en (fun _ => M) y) :=
          Finset.sum_congr rfl fun y _ => by
            simp only [Finset.prod_mul_distrib, AuxiliaryTheory.SignedSumProduct.prod_boolIndicator, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, shiftedBlockOp eg (A i) (on i) (agreeOff wd i) v (Sum.elim (x v) (patchState en sl θ v)) :=
          (sum_patchState_eq_indicator_sum hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn =>
              h (Finset.prod_eq_one fun v _ => hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1)) :=
          sum_prod_sigma (U := fun i : {i // on i} => Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) => ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn => h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

lemma HasLinkedLocalExpansion.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → LaurentPoly} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → LaurentPoly} (h : HasLinkedLocalExpansion N en n g cl lv op) (HasBlockViolation : I → Prop) :
    HasLinkedLocalExpansion (N + card V * countSatisfying HasBlockViolation) en n (fun x => indicator2 (∀ i, ¬ HasBlockViolation i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => indicator2 (¬ HasBlockViolation i) := by
  refine ⟨fun v c => ?_, ?_, fun x => ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.constantLift (indicator2 (¬ HasBlockViolation i)) ?_
      by_cases hb : HasBlockViolation i <;> simp [indicator2, hb]
  · dsimp only
    have hb : ∀ v, countSatisfying (fun c : C ⊕ I => c.elim (op v) (fun i _ => indicator2 (¬ HasBlockViolation i)) ≠ 1) ≤
        countSatisfying (op v · ≠ 1) + countSatisfying HasBlockViolation := fun v => by
      rw [count_sum2]
      exact Nat.add_le_add_left (count_mono2 fun i hi => by_contra fun hb => hi (funext fun _ => by simp [indicator2, hb])) _
    calc _ ≤ ∑ v, (countSatisfying (lv v) + countSatisfying (op v · ≠ 1) + countSatisfying HasBlockViolation) :=
          Finset.sum_le_sum fun v _ => by have := hb v; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.add_le_add_right h.2.1 _
  · dsimp only
    rw [h.2.2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      AuxiliaryTheory.SignedSumProduct.prod_boolIndicator, forall_const]
    ring

end FiniteGroupSums

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
