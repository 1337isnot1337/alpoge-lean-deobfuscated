/- Reading edition
Develops size bounds for relational sum-product representations of indicators, covering
conjunctions, products, auxiliary-variable sums, unique-witness elimination and binary
comparisons with carry, plus rank-based compaction of indexed families.
-/

module

public import P.Auxiliary.V.ValuationBasedRepresentationSizePart2
import P.Auxiliary.L.LocalRelationVariableSubstitution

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
variable [V₀ : Val]
lemma bool_indicator_and (p q : Prop) : (indicator2 (p ∧ q) : LaurentPoly) = indicator2 p * indicator2 q := (indicator_mul p q).symm
lemma indicator_forall_eq_prod {J : Type} [Fintype J] (p : J → Prop) : (indicator2 (∀ j, p j) : LaurentPoly) = ∏ j, indicator2 (p j) :=
  (prod_boolIndicator p).symm
lemma Carry2.sum_indicator_eq_mul {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (indicator2 (p b) : LaurentPoly) = indicator2 q := by
  simp only [h, ← indicator_mul]
  simp [indicator_eq_one_eq_self]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → LaurentPoly}

namespace hasSizeBound
lemma mono (h : hasSizeBound s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : hasSizeBound s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).symm.trans (h3 x)⟩
lemma comp (h : hasSizeBound s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, DependsOnOneCoord fun x => g x i) :
    hasSizeBound s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).sub2 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  refine (h3 (g x)).trans (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  rw [LocalRelation.ev_substitution]
  congr 1
  funext t
  dsimp only
  rcases arg c t with i | b
  exacts [hφ i x, rfl]
lemma val {f g k : (ι → F) → F} (hf : DependsOnOneCoord f) (hg : DependsOnOneCoord g) (hk : DependsOnOneCoord k) (p : F → F → F → LaurentPoly)
    (hp : ∀ a b c, IsSign (p a b c) := by solve_witt_identities) : hasSizeBound 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (fun t => .inl (![i, j, l] t))
    fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by
      rw [Fintype.sum_unique, Fintype.prod_unique]; simp only [hf, hg, hk]; exact hq _ _ _⟩
lemma of_has_mono [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.Has2 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, DependsOnOneCoord (g · k)) : hasSizeBound 1 fun x => SignedSumProduct.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  have hx : g x = fun k => φ k (x (r k)) := funext fun k => hr k x
  simp [LocalRelation.ev, ht, hψ, e.injective.extend_apply, hx]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @hasSizeBound V _ s Φ) : @hasSizeBound V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => LocalRelation.nonempty_lift_int h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => (hf c _).symm)⟩
lemma lift (H : hasPlainSizeBound s Φ) : hasSizeBound s Φ := lift' (Val.empty_le _) H
lemma one2 {f g k : (ι → F) → F} (hf : DependsOnOneCoord f) (hg : DependsOnOneCoord g) (hk : DependsOnOneCoord k) (p : F → F → F → Prop) :
    hasSizeBound 1 fun x => indicator2 (p (f x) (g x) (k x)) := val hf hg hk fun a b c => indicator2 (p a b c)
lemma prod_sum_size {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, hasSizeBound (s j) (Φ j)) :
    hasSizeBound (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id fun a => ⟨c.1, a⟩,
    fun c => rel c.1 c.2, by simpa using Finset.sum_le_sum fun j _ => h1 j,
    by simpa using Finset.sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  refine ((Finset.prod_congr rfl fun j _ => h3 j x).trans (sum_prod_sigma _).symm).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext t
  dsimp only
  rcases arg j c t with i | a <;> rfl
lemma mul (h : hasSizeBound s Φ) (h' : hasSizeBound s' Ψ) : hasSizeBound (s + s') fun x => Φ x * Ψ x :=
  (prod_sum_size (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by
    cases b
    exacts [h', h]).mono (by simp [Fintype.sum_bool]) fun x => by simp [Fintype.prod_bool]
lemma conj2 {p q : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) (h' : hasSizeBound s' fun x => indicator2 (q x)) :
    hasSizeBound (s + s') fun x => indicator2 (p x ∧ q x) := (h.mul h').mono le_rfl fun x => indicator_mul _ _
lemma sum2 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → LaurentPoly} (h : hasSizeBound s Φ) :
    hasSizeBound (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  refine Eq.trans ?_ (sum_sum_type_fun _).symm
  refine Finset.sum_congr rfl fun b _ => (h3 _).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  congr 1
  funext t
  dsimp only
  rcases arg c t with (i | b') | a' <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : hasSizeBound s fun x => indicator2 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    hasSizeBound (Fintype.card B + s) fun x => indicator2 (q x) :=
  h.sum2.mono le_rfl fun x => Carry2.sum_indicator_eq_mul (p := fun b => p (Sum.elim x b)) (f x) (e x)
end hasSizeBound

private lemma eq_zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma binary_comparison_step_iff (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · revert a b c E C
    decide
  · obtain ⟨-, rfl⟩ := hE
    rcases eq_zero_or_one a with rfl | rfl <;> rcases eq_zero_or_one b with rfl | rfl <;> rcases eq_zero_or_one c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> first | omega | (constructor <;> intro <;> omega)

lemma Carry2.binary_lt_with_carry (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, DependsOnOneCoord fun x => a x i) →
    (∀ i, DependsOnOneCoord fun x => b x i) → DependsOnOneCoord ci → DependsOnOneCoord co →
    hasSizeBound (5 * n + 1) fun x =>
      indicator2 (co x = 1 ↔ binaryEncode (a x) < binaryEncode (b x) ∨ binaryEncode (a x) = binaryEncode (b x) ∧ ci x = 1) := by
  induction n with
  | zero =>
    intro ι a b ci co ha hb hci hRouting3
    exact hasSizeBound.mono (hasSizeBound.one2 hRouting3 hci hci fun o c _ => (o = 1 ↔ c = 1)) le_rfl fun x => by simp [binaryEncode_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hci hRouting3
    have E := DependsOnOneCoord.coord3 (ι := ι ⊕ Bool) (.inr false)
    have C := DependsOnOneCoord.coord3 (ι := ι ⊕ Bool) (.inr true)
    have hn : ∀ v : Fin (n + 1) → F, binaryEncode v = (v 0).val + 2 * binaryEncode fun i => v i.succ := fun v => by
      simp only [binaryEncode_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine hasSizeBound.mono (hasSizeBound.elim (hasSizeBound.conj2 (hasSizeBound.conj2 (hasSizeBound.conj2
      (hasSizeBound.one2 E ((ha 0).reindex2 Sum.inl) ((hb 0).reindex2 Sum.inl) fun e u v => e = u + v)
      (hasSizeBound.one2 E C (hci.reindex2 Sum.inl) fun e c d => e = 0 → c = d))
      (hasSizeBound.one2 E C ((hb 0).reindex2 Sum.inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).reindex2 Sum.inl) (fun i => (hb i.succ).reindex2 Sum.inl) C
        (hRouting3.reindex2 Sum.inl)))
      (fun x t => if t then (if a x 0 = b x 0 then ci x else b x 0) else a x 0 + b x 0)
      fun x t => ?_) (by simp only [Fintype.card_bool]; omega) fun _ => rfl
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact binary_comparison_step_iff ..

private lemma final_carry_compare_iff (t : Unit → F) (A B A' B' N : ℕ) (hA : A' < N) (hB : B' < N) :
    ((t () = 1 ↔ A' < B' ∨ A' = B' ∧ (0 : F) = 1) ∧ ((1 : F) = 1 ↔ A < B ∨ A = B ∧ t () = 1)) ↔
      t = (fun _ => Comp.indicator2 (A' < B')) ∧ A * N + A' < B * N + B' := by
  rw [show t = (fun _ => Comp.indicator2 (A' < B')) ↔ t () = Comp.indicator2 (A' < B') from
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩]
  generalize t () = u
  have key : A < B ∨ A = B ∧ A' < B' ↔ A * N + A' < B * N + B' := by
    rcases lt_trichotomy A B with h1 | rfl | h1
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  rcases eq_zero_or_one u with rfl | rfl <;> by_cases hx : A' < B' <;> simp +decide [hx, Comp.indicator2, ← key]

lemma hasSizeBound.concat_binary_lt [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, DependsOnOneCoord fun x => a x i) (hb : ∀ i, DependsOnOneCoord fun x => b x i) (ha' : ∀ i, DependsOnOneCoord fun x => a' x i)
    (hb' : ∀ i, DependsOnOneCoord fun x => b' x i) : hasSizeBound (5 * (n + n') + 3) fun x =>
      indicator2 (binaryEncode (a x) * 2 ^ n' + binaryEncode (a' x) < binaryEncode (b x) * 2 ^ n' + binaryEncode (b' x)) := by
  have u := DependsOnOneCoord.coord3 (ι := ι ⊕ Unit) (.inr ())
  exact hasSizeBound.mono (hasSizeBound.elim (hasSizeBound.conj2 (Carry2.binary_lt_with_carry n' (fun i => (ha' i).reindex2 Sum.inl)
    (fun i => (hb' i).reindex2 Sum.inl) (DependsOnOneCoord.const 0) u)
    (Carry2.binary_lt_with_carry n (fun i => (ha i).reindex2 Sum.inl) (fun i => (hb i).reindex2 Sum.inl) u (DependsOnOneCoord.const 1)))
    (fun x _ => Comp.indicator2 (binaryEncode (a' x) < binaryEncode (b' x))) fun x t =>
      final_carry_compare_iff t (binaryEncode (a x)) (binaryEncode (b x)) (binaryEncode (a' x)) (binaryEncode (b' x)) _ (binaryEncode_lt_two_pow _) (binaryEncode_lt_two_pow _))
    (by simp only [Fintype.card_unit]; omega) fun _ => rfl

lemma indicator_eq_one_self (a : F) : indicator2 (a = 1) = a := Comp.indicator_eq_one_eq_self a
lemma auxiliarySpace_iff : hasSizeBound s Φ ↔ ∃ (A natSmulCancels : Type) (_ : Fintype A) (_ : Fintype natSmulCancels) (arg : natSmulCancels → RelationInput → ι ⊕ A)
    (rel : natSmulCancels → LocalRelation), card A ≤ s ∧ card natSmulCancels ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma of_size_le (h : hasSizeBound s Φ) (hs : s ≤ s') : hasSizeBound s' Φ := h.mono hs fun _ => rfl
lemma congr_fun2 (h : hasSizeBound s Φ) (e : ∀ x, Ψ x = Φ x) : hasSizeBound s Ψ := h.mono le_rfl fun x => (e x).symm
lemma reindex_vars (h : hasSizeBound s Φ) (r : ι → κ) : hasSizeBound s fun x => Φ fun i => x (r i) :=
  h.comp fun i => DependsOnOneCoord.coord3 (r i)
lemma atom_relation {f g k : (ι → F) → F} (hf : DependsOnOneCoord f) (hg : DependsOnOneCoord g) (hk : DependsOnOneCoord k) (p : F → F → F → Prop) :
    hasSizeBound 1 fun x => indicator2 (p (f x) (g x) (k x)) := hasSizeBound.one2 hf hg hk p
lemma prod_uniform {J : Type} [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, hasSizeBound s (Φ j)) :
    hasSizeBound (Fintype.card J * s) fun x => ∏ j, Φ j x := (hasSizeBound.prod_sum_size h).mono (by simp) fun _ => rfl
lemma indicator_and {p q : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x))
    (h' : hasSizeBound s' fun x => indicator2 (q x)) : hasSizeBound (s + s') fun x => indicator2 (p x ∧ q x) := h.conj2 h'
lemma indicator_forall {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, hasSizeBound s fun x => indicator2 (p j x)) : hasSizeBound (Fintype.card J * s) fun x => indicator2 (∀ j, p j x) :=
  (prod_uniform h).mono le_rfl fun x => prod_boolIndicator fun j => p j x
lemma sum_aux_vars {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → LaurentPoly} (h : hasSizeBound s Φ) :
    hasSizeBound (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.sum2
lemma elim_unique_witness {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : hasSizeBound s fun x => indicator2 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : hasSizeBound (Fintype.card B + s) fun x => indicator2 (q x) :=
  h.elim f e

lemma hasGraphSizeBound.use [Fintype κ] {g : (ι → F) → κ → F} (h : hasGraphSizeBound s g) {Φ : (ι ⊕ κ → F) → LaurentPoly}
    (h' : hasSizeBound s' Φ) : hasSizeBound (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  congr_fun2 (sum_aux_vars ((hasSizeBound.lift h).mul h')) fun x => (sum_indicator_eq_mul_right (g x) fun b => Φ (Sum.elim x b)).symm

def growthRate {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def valueAtRank {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ growthRate S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma rank_lt_card (h : S j) : growthRate S j < #{j | S j} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma rank_injective (h : S i) (h' : S j) (e : growthRate S i = growthRate S j) : i = j := by
  have key : ∀ {i j}, S i → Fintype.equivFin J i < Fintype.equivFin J j → growthRate S i < growthRate S j :=
    fun {i j} hi hij => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma exists_rank_eq {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ growthRate S j = n := by
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := {j | S j})
    (t := Finset.range #{j | S j}) (fun j _ => growthRate S j)
    (fun j hj => Finset.mem_range.2 (rank_lt_card (Finset.mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => rank_injective (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 e) (by simp) n
    (Finset.mem_range.2 h)
  exact ⟨j, (Finset.mem_filter.1 hj).2, e.symm⟩
lemma compact_at_rank (h : S j) : valueAtRank S v (growthRate S j) = v j := by
  have hx : ∃ i, S i ∧ growthRate S i = growthRate S j := ⟨j, h, rfl⟩
  rw [valueAtRank, dif_pos hx, rank_injective hx.choose_spec.1 h hx.choose_spec.2]
lemma compact_of_card_le {n : ℕ} (h : #{j | S j} ≤ n) : valueAtRank S v n = 0 := by
  rw [valueAtRank, dif_neg]
  rintro ⟨j, hj, e⟩
  have := rank_lt_card hj
  omega
end

end
end AuxiliaryTheory.SignedSumProduct
