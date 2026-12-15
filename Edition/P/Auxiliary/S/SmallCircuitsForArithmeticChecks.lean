/- Reading edition
Builds small sum–product circuits over ZMod 2 inputs that test equality, binary addition
with carry, sums, table lookups, counting and conditionals, plus supporting binary
encoding and summation identities.
-/

module

public import P.Auxiliary.C.CompactionAndLocalizationCircuits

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
variable {ι κ : Type} {s s' : ℕ}

lemma circuit_comp_coords {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, DependsOnOneCoord (g · k)) (Φ : (K → F) → LaurentPoly)
    (hΦ : ∀ x, IsSign (Φ x) := by witt_simp) : hasSizeBound (8 * 2 ^ card K) fun x => Φ (g x) := (representable_sign_table K Φ hΦ).comp hg
lemma circuit_indicator_eq {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, DependsOnOneCoord (f · k)) (hg : ∀ k, DependsOnOneCoord (g · k)) :
    hasSizeBound (card K) fun x => indicator2 (f x = g x) :=
  (indicator_forall fun k => atom_relation (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma binaryEncode_succ {n} (c : Fin (n + 1) → F) : binaryEncode c = (c 0).val + 2 * binaryEncode fun i => c i.succ := by
  simp only [binaryEncode_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma eq_binaryDecode_of_encode_eq {n k} {a : Fin n → F} (h : binaryEncode a = k) : a = binaryDecode n k :=
  binaryEncode_injective (by rw [binaryEncode_binaryDecode (h ▸ binaryEncode_lt_two_pow a), h])

lemma circuit_add_with_carry (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, DependsOnOneCoord (a · i)) → (∀ i, DependsOnOneCoord (b · i)) → (∀ i, DependsOnOneCoord (c · i)) → DependsOnOneCoord ci →
    hasSizeBound (257 * n + 1) fun x => indicator2 (binaryEncode (c x) = binaryEncode (a x) + binaryEncode (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => congr_fun2 (atom_relation hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [binaryEncode_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : DependsOnOneCoord fun x : ι ⊕ Unit → F => x (.inr ()) := DependsOnOneCoord.coord3 _
    refine of_size_le (elim_unique_witness (indicator_and (circuit_comp_coords (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).reindex2 Sum.inl, (hb 0).reindex2 Sum.inl, (hc 0).reindex2 Sum.inl, hi.reindex2 Sum.inl, v])
      fun w => indicator2 ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).reindex2 Sum.inl)
        (fun i => (hb _).reindex2 Sum.inl) (fun i => (hc _).reindex2 Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, binaryEncode_succ (a x), binaryEncode_succ (b x), binaryEncode_succ (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (binaryEncode fun i => a x i.succ) = A, (binaryEncode fun i => b x i.succ) = B, (binaryEncode fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma circuit_sum_encodings [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, DependsOnOneCoord (a · j i)) (ho : ∀ i, DependsOnOneCoord (o · i)) :
    hasSizeBound (300 * (card J + 1) * (w + 1)) fun x => indicator2 (binaryEncode (o x) = ∑ j, binaryEncode (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, DependsOnOneCoord (a · j i)) → (∀ i, DependsOnOneCoord (o · i)) →
      hasSizeBound (300 * (#S + 1) * (w + 1)) fun x => indicator2 (binaryEncode (o x) = ∑ j ∈ S, binaryEncode (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (circuit_add_with_carry w ho ho ho (DependsOnOneCoord.const 0)).mono (by simp; omega) fun x =>
        boolIndicator_congr (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine of_size_le (elim_unique_witness (indicator_and (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).reindex2 Sum.inl) fun i => DependsOnOneCoord.coord3 _) (circuit_add_with_carry w (fun i => (ha j i).reindex2 Sum.inl)
        (fun i => DependsOnOneCoord.coord3 (.inr i)) (fun i => (ho i).reindex2 Sum.inl) (DependsOnOneCoord.const 0)))
        (fun x => binaryDecode w (∑ j ∈ S, binaryEncode (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨eq_binaryDecode_of_encode_eq h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := binaryEncode_lt_two_pow (o x)
      have e : binaryEncode u = _ := h.1 ▸ binaryEncode_binaryDecode (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def tensorPow_regroup {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma binaryEncode_padTo {n w} (h : n ≤ w) (a : Fin n → F) : binaryEncode (tensorPow_regroup w a) = binaryEncode a := by
  rw [binaryEncode_eq_sum, binaryEncode_eq_sum, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [tensorPow_regroup, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [tensorPow_regroup, this, this.trans_le h]
lemma dependsOnOneCoord_padTo [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, DependsOnOneCoord (a · i)) (i) :
    DependsOnOneCoord fun x => tensorPow_regroup w (a x) i := DependsOnOneCoord.dite2 (fun _ => h _) fun _ => DependsOnOneCoord.const _

lemma circuit_substitute_encoded {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (hWitness : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : hasSizeBound s fun x : ι ⊕ G × Fin w → F => indicator2 (∀ g, binaryEncode (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : hasSizeBound s' fun x : ι ⊕ G × Fin w → F => indicator2 (p (fun i => x (.inl i)) fun g => binaryEncode fun i => x (.inr (g, i)))) :
    hasSizeBound (card G * w + (s + s')) fun x => indicator2 (p x (v x)) := by
  refine of_size_le (elim_unique_witness (indicator_and h h') (fun x k => binaryDecode w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (eq_binaryDecode_of_encode_eq (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [binaryEncode_binaryDecode (hWitness ..), implies_true, true_and] using h

lemma circuit_lookup_eq [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, DependsOnOneCoord (a · j k)) (ho : ∀ j k, DependsOnOneCoord (o · j k))
    (hg : ∀ j k, DependsOnOneCoord (g · j k)) : hasSizeBound (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => indicator2 (∀ j, o x j = g x (a x j)) := by
  refine (consistency_rule ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, DependsOnOneCoord.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => boolIndicator_congr
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma circuit_count_le {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, DependsOnOneCoord (act · j))
    (hIndexJ : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    hasSizeBound (20 * (card J + 1) * (w + 1)) fun x => indicator2 (height_bound_of_offdiag (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, DependsOnOneCoord fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  have hc : ∀ (p : J → Prop) t, binaryEncode (binaryDecode (w + 1) (height_bound_of_offdiag p t)) = height_bound_of_offdiag p t := fun p t =>
    binaryEncode_binaryDecode ((card_le_univ _).trans_lt hIndexJ)
  refine of_size_le (elim_unique_witness (indicator_and (prefix_count_circuit (fun j => (ha j).reindex2 Sum.inl) fun t k => v (t, k))
    (SignedSumProduct.Carry2.binary_lt_with_carry (w + 1) (fun k => v (.last _, k)) (fun k => DependsOnOneCoord.const (binaryDecode (w + 1) n k))
      (DependsOnOneCoord.const 1) (DependsOnOneCoord.const 1))) (fun x p => binaryDecode (w + 1) (height_bound_of_offdiag (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, binaryEncode_binaryDecode hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (binaryEncode_injective ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma circuit_four_input_pred {ι : Type} {a b c e : (ι → F) → F} (ha : DependsOnOneCoord a) (hb : DependsOnOneCoord b) (hc : DependsOnOneCoord c) (he : DependsOnOneCoord e)
    (p : F → F → F → F → Prop) : hasSizeBound 128 fun x => indicator2 (p (a x) (b x) (c x) (e x)) :=
  circuit_comp_coords (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => indicator2 (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma compact_congr (h : ∀ j, S j → v j = v' j) : exists_bounded_two_variety_data S v = exists_bounded_two_variety_data S v' := funext fun i => by
  unfold exists_bounded_two_variety_data; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma compact_apply_comm {K : Type} (v : J → K → F) (i k) : exists_bounded_two_variety_data S v i k = exists_bounded_two_variety_data S (v · k) i := by
  unfold exists_bounded_two_variety_data; split_ifs <;> rfl
lemma indicator_eq_one_iff {p : Prop} : (indicator2 p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma extend_zero_eq_iff {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma dependsOnOneCoord_extend {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    DependsOnOneCoord fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := DependsOnOneCoord.dite2 (fun _ => .coord3 _) fun _ => .const _

lemma circuit_partial_apply {D : Type} {Φ : (D ⊕ ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (d : D → F) :
    hasSizeBound (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : DependsOnOneCoord fun x : ι ⊕ Unit → F => x (.inr ()) := DependsOnOneCoord.coord3 _
  refine congr_fun2 (of_size_le (sum_aux_vars ((atom_relation z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_indicator_eq_mul_right (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma exists_pow_le_two_pow (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma circuit_ite {Φ Ψ : (ι → F) → LaurentPoly} {b : (ι → F) → F} (hb : DependsOnOneCoord b) (h : hasSizeBound s Φ) (h' : hasSizeBound s' Ψ) :
    hasSizeBound (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  congr_fun2 ((conditional_rule _ _ _ _ hb h).mul (conditional_rule _ _ _ _ (hb.map fun a => indicator2 (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma ite_indicator_eq (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then indicator2 p else indicator2 q : LaurentPoly) = indicator2 ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma circuit_of_bounded_formula {A : ℕ} {Φ : (ι → F) → LaurentPoly} (h : DependsOnAtMost A Φ) (hΦ : ∀ x, IsSign (Φ x) := by witt_simp) :
    hasSizeBound (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact of_size_le (congr_fun2 (circuit_comp_coords (K := s) (fun k => .coord3 k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma sum_indicator_support_eq_extend {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → LaurentPoly) :
    ∑ y, indicator2 (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [boolIndicator_of_false fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [indicator_eq_one_eq_self, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def size2 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_sum_elim {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → LaurentPoly) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := sum_mul_sum_index_functions f
lemma zmod2_eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end AuxiliaryTheory.SignedSumProduct
