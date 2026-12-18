/- Reading edition
Defines prefix-sum offsets via Fintype.equivFin and rewrites patchState sums as
EndpointsAgreeOnPrefix indicator sums. Combines active shiftedBlockOp blocks into
HasLinkedLocalExpansion (2 ≤ z, M ≤ z) and adds guard to impose ∀ i, ¬ badLocus i on nonempty V.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFramework

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace OneHotPermutationExpansion

section FiniteWeights
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def blockOffset (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma offset_add_self_eq_sum_le (w : I → ℕ) (i : I) :
    blockOffset w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [this, blockOffset, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  · have : Fintype.equivFin I j ≠ Fintype.equivFin I i := fun h => e ((Fintype.equivFin I).injective h)
    simp [e, le_iff_lt_or_eq, this]

lemma offset_add_le_offset_of_lt (h : Fintype.equivFin I i < Fintype.equivFin I i') : blockOffset w i + w i ≤ blockOffset w i' := by
  rw [offset_add_self_eq_sum_le, blockOffset]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h1.trans_lt h) h2, zero_le, le_rfl]

lemma offset_add_le_sum (w : I → ℕ) (i : I) : blockOffset w i + w i ≤ ∑ i, w i := by
  rw [offset_add_self_eq_sum_le]
  refine sum_le_sum fun j _ => ?_
  split_ifs
  exacts [le_rfl, zero_le]

lemma eq_of_offset_add_eq (hk : k < w i) (hk' : k' < w i') (h : blockOffset w i + k = blockOffset w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with e | e | e
  · have := offset_add_le_offset_of_lt (w := w) e; omega
  · exact (Fintype.equivFin I).injective e
  · have := offset_add_le_offset_of_lt (w := w) e; omega

lemma exists_offset_add_eq (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ blockOffset w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨blockOffset w a.1 + a.2, (Nat.add_lt_add_left a.2.2 _).trans_le (offset_add_le_sum w a.1)⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : blockOffset w i + k = blockOffset w i' + k' := congrArg Fin.val h
    obtain rfl := eq_of_offset_add_eq k.2 k'.2 h
    rw [Fin.ext (Nat.add_left_cancel h)]
  obtain ⟨⟨i, k⟩, h⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val h⟩
end FiniteWeights

variable {𝓦 : LocalFunctionFamily} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def patchState (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma patchState_apply_slot {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : patchState en sl θ v (p, sl a) = θ a p := by
  simp only [patchState, ite_eq_left h, hi.extend_apply]

lemma sum_patchState_eq_indicator_sum {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → LaurentPoly) : ∑ θ : S → P → 𝓦.W, Φ (patchState en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, indicator2 (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        indicator2 (EndpointsAgreeOnPrefix en (fun _ => M) y) := by
  refine Fintype.sum_of_injective (patchState (𝓦 := 𝓦) en sl) (fun θ θ' h => funext₂ fun a p => ?_) _ _ (fun y hy => ?_)
    fun θ => ?_
  · rw [← patchState_apply_slot (en := en) hi θ ⟨true, rfl⟩, h, patchState_apply_slot hi θ' ⟨true, rfl⟩]
  · by_contra hNonzero
    have hRightIndicator := of_indicator_ne_zero (right_ne_zero_of_mul hNonzero)
    have hLeftIndicator := of_indicator_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hNonzero))
    refine hy ⟨fun a p => y (en p true) (p, sl a), funext₂ fun v ⟨p, s⟩ => ?_⟩
    by_cases hQ : (∃ b, en p b = v) ∧ s < M
    · obtain ⟨a, rfl⟩ := (hr s).2 hQ.2
      rw [patchState_apply_slot hi _ hQ.1]
      obtain ⟨_ | _, rfl⟩ := hQ.1
      exacts [(hRightIndicator p _ hQ.2).symm, rfl]
    · rw [hLeftIndicator v (p, s) hQ, patchState]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr s).1 e⟩
      · rfl
  · rw [bool_indicator_of_true, bool_indicator_of_true, one_mul, mul_one]
    · intro p s hs
      obtain ⟨a, rfl⟩ := (hr s).2 hs
      rw [patchState_apply_slot hi _ ⟨false, rfl⟩, patchState_apply_slot hi _ ⟨true, rfl⟩]
    · intro v s hQ
      rw [patchState]
      split_ifs with h
      · exact Function.extend_apply' _ _ _ fun e => hQ ⟨h, (hr _).1 e⟩
      · rfl

variable [hz : Fact (2 ≤ z)]
def boxCoord (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma boxCoord_val_of_lt {n : ℕ} (h : n < z) : (boxCoord z n : ℕ) = n := Nat.mod_eq_of_lt h

def shiftedBlockOp (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → LaurentPoly) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : LaurentPoly :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, boxCoord z (o + q.2))) else 1

lemma shiftedBlockOp_admissible (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → LaurentPoly} (hA : ∀ v, 𝓦.AdmissibleAt _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.AdmissibleAt (Λ ⊕ P × Fin z) (shiftedBlockOp eg A on o v) := by
  unfold shiftedBlockOp
  by_cases h : on
  · simpa only [h, ite_true] using LocalFunctionFamily.comp (hA v) _
  · simpa only [h, ite_false] using 𝓦.constantLift 1 (.inr rfl)

lemma concat_gadget_of_blocks (eg : V → E → P) (hEndpoint3 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → LaurentPoly) (hA : ∀ i v, 𝓦.AdmissibleAt _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (hMLeZ2 : M ≤ z) :
    HasLinkedLocalExpansion (card V * (card P * M + countSatisfying on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => shiftedBlockOp eg (A i) (on i) (blockOffset wd i) v := by
  refine ⟨fun v i => shiftedBlockOp_admissible eg (hA i) _ _ v,
    sum_le_card_nsmul _ _ _ fun v _ => add_le_add ?_ (count_mono2 fun i hi => ?_), fun x => ?_⟩
  · rw [count_prod2]
    refine sum_le_card_nsmul _ _ _ fun p _ => (count_mono2 fun s h => h.2).trans ?_
    simp [count_eq_card_filter, Fin.card_filter_val_lt]
  · by_contra h
    exact hi (funext fun w => ite_eq_right h)
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => boxCoord z (blockOffset wd a.1 + a.2)
  have lt : ∀ a : Σ i : {i // on i}, Fin (m i), a.2 < wd a.1 := fun a => by rw [hw, ite_eq_left a.1.2]; exact a.2.2
  have hOffsetLt : ∀ a : Σ i : {i // on i}, Fin (m i), blockOffset wd a.1 + a.2 < M := fun a =>
    (Nat.add_lt_add_left (lt a) _).trans_le (hM ▸ offset_add_le_sum wd a.1)
  have val : ∀ a, (sl a : ℕ) = blockOffset wd a.1 + a.2 := fun a => boxCoord_val_of_lt ((hOffsetLt a).trans_le hMLeZ2)
  have hi : sl.Injective := fun a a' h => by
    have h := congrArg Fin.val h
    rw [val, val] at h
    have e := Subtype.ext (eq_of_offset_add_eq (lt a) (lt a') h)
    obtain ⟨i, k⟩ := a
    obtain ⟨i', k'⟩ := a'
    obtain rfl : i = i' := e
    rw [show k = k' from Fin.ext (Nat.add_left_cancel h)]
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := fun s => by
    refine ⟨fun ⟨a, e⟩ => e ▸ val a ▸ hOffsetLt a, fun hs => ?_⟩
    obtain ⟨i, k, hk, e⟩ := exists_offset_add_eq (hM ▸ hs)
    have ho : on i := by
      by_contra ho
      simp [hw, ho] at hk
    rw [hw, ite_eq_left ho] at hk
    exact ⟨⟨⟨i, ho⟩, k, hk⟩, Fin.ext ((val _).trans e)⟩
  simp only [prod_mul_distrib, prod_boolIndicator, id]
  rw [← sum_patchState_eq_indicator_sum hi hr fun y => ∏ v, ∏ i, shiftedBlockOp eg (A i) (on i) (blockOffset wd i) v (Sum.elim (x v) (y v))]
  have sub : ∀ T : I → LaurentPoly, (∏ i, if on i then T i else 1) = ∏ i : {i // on i}, T i := fun T => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) T
  have comm : ∀ i, ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) =
      ∑ θ : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ q.2 (eg v q.1)) := fun i =>
    Fintype.sum_equiv (Equiv.piComm fun _ _ => 𝓦.W) _ _ fun _ => rfl
  simp only [sub, comm, shiftedBlockOp, ← sum_prod_sigma]
  refine sum_congr rfl fun θ _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun v _ => prod_congr rfl fun i _ => congrArg _ (funext ?_)
  rintro (l | ⟨e, k⟩)
  · rfl
  · exact (patchState_apply_slot hi θ (hEndpoint3 v e) ⟨i, k⟩).symm

lemma HasLinkedLocalExpansion.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → LaurentPoly} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → LaurentPoly} (h : HasLinkedLocalExpansion N en n g cl lv op) (badLocus : I → Prop) :
    HasLinkedLocalExpansion (N + card V * countSatisfying badLocus) en n (fun x => indicator2 (∀ i, ¬ badLocus i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => indicator2 (¬ badLocus i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun x => ?_⟩
  · rintro v (c | i)
    · exact h1 v c
    · exact 𝓦.constantLift _ (by by_cases h : badLocus i; exacts [.inl (bool_indicator_of_false (not_not.2 h)), .inr (bool_indicator_of_true h)])
  · simp only [count_sum2, ← add_assoc, sum_add_distrib] at h2 ⊢
    refine add_le_add h2 (sum_le_card_nsmul _ _ _ fun v _ => count_mono2 fun i hi => ?_)
    by_contra h
    exact hi (funext fun _ => bool_indicator_of_true h)
  · simp only [h3, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_assoc, prod_mul_distrib, prod_boolIndicator,
      mul_sum, forall_const]
    exact sum_congr rfl fun y _ => by ring

end OneHotPermutationExpansion

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
