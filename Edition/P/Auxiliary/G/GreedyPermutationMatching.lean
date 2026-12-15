/- Reading edition
Constructs an injective partial matching by scanning permutations, bounds unmatched
equal-tag entries on at least one side, and represents matched flags and transported
values.
-/

module

public import P.Auxiliary.S.SparseSupportRoutingCompression
public import P.Auxiliary.P.PermutationHittingAndTaggedPairs

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

namespace GreedyMatching
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def CanMatch (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def remainingLeft (a : J) : F := A a + indicator2 (CanMatch E g A B a)
def remainingRight (s : J) : F := B s + indicator2 (CanMatch E g A B (g.symm s))
def greedyMatch : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: equalityExponent, A, B, a => if CanMatch E g A B a then some (g a) else greedyMatch equalityExponent (remainingLeft E g A B) (remainingRight E g A B) a

variable {E g A B} {equalityExponent : List (Equiv.Perm J)} {a a' s : J}

lemma remaining_left_eq_one_iff : remainingLeft E g A B a = 1 ↔ A a = 1 ∧ ¬ CanMatch E g A B a := by
  by_cases h : CanMatch E g A B a
  · simp [remainingLeft, h, h.1]
  · simp [remainingLeft, h]

lemma remaining_right_eq_one_iff : remainingRight E g A B s = 1 ↔ B s = 1 ∧ ¬ CanMatch E g A B (g.symm s) := by
  by_cases h : CanMatch E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [remainingRight, h, this]
  · simp [remainingRight, h]

lemma greedy_match_cons_of_can_match (h : CanMatch E g A B a) : greedyMatch E (g :: equalityExponent) A B a = some (g a) := by simp [greedyMatch, h]
lemma greedy_match_cons_of_cannot_match (h : ¬ CanMatch E g A B a) : greedyMatch E (g :: equalityExponent) A B a = greedyMatch E equalityExponent (remainingLeft E g A B) (remainingRight E g A B) a := by
  simp [greedyMatch, h]

lemma greedy_match_valid (h : greedyMatch E equalityExponent A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction equalityExponent generalizing A B with
  | nil => exact absurd h nofun
  | cons g equalityExponent ih =>
    by_cases c : CanMatch E g A B a
    · obtain rfl := Option.some.inj ((greedy_match_cons_of_can_match c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((greedy_match_cons_of_cannot_match c).symm.trans h)
      exact ⟨(remaining_left_eq_one_iff.1 h1).1, (remaining_right_eq_one_iff.1 h2).1, h3⟩

lemma greedy_match_tail_none_of_matched (h : CanMatch E g A B a) : greedyMatch E equalityExponent (remainingLeft E g A B) (remainingRight E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (remaining_left_eq_one_iff.1 (greedy_match_valid e).1).2 h

lemma greedy_match_injective (h : greedyMatch E equalityExponent A B a = some s) (h' : greedyMatch E equalityExponent A B a' = some s) : a = a' := by
  induction equalityExponent generalizing A B with
  | nil => exact absurd h nofun
  | cons g equalityExponent ih =>
    have gridContraction : ∀ {a a'}, CanMatch E g A B a → ¬ CanMatch E g A B a' → greedyMatch E (g :: equalityExponent) A B a = some s →
        greedyMatch E (g :: equalityExponent) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((greedy_match_cons_of_can_match c).symm.trans h)
      exact (remaining_right_eq_one_iff.1 (greedy_match_valid ((greedy_match_cons_of_cannot_match c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : CanMatch E g A B a <;> by_cases c' : CanMatch E g A B a'
    · rw [greedy_match_cons_of_can_match c] at h
      rw [greedy_match_cons_of_can_match c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (gridContraction c c' h)
    · exact absurd h (gridContraction c' c h')
    · exact ih ((greedy_match_cons_of_cannot_match c).symm.trans h) ((greedy_match_cons_of_cannot_match c').symm.trans h')

lemma unmatched_pair_avoided (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : greedyMatch E equalityExponent A B a = none)
    (h' : ∀ a', greedyMatch E equalityExponent A B a' ≠ some s) : ∀ g ∈ equalityExponent, g a ≠ s := by
  induction equalityExponent generalizing A B with
  | nil => exact nofun
  | cons g equalityExponent ih =>
    have c : ¬ CanMatch E g A B a := fun c => absurd ((greedy_match_cons_of_can_match c).symm.trans h) nofun
    have c' : ¬ CanMatch E g A B (g.symm s) := fun c => h' _ ((greedy_match_cons_of_can_match c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (remaining_left_eq_one_iff.2 ⟨ha, c⟩)
      (remaining_right_eq_one_iff.2 ⟨hs, c'⟩) ((greedy_match_cons_of_cannot_match c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (greedy_match_cons_of_cannot_match (remaining_left_eq_one_iff.1 (greedy_match_valid n).1).2).trans n

lemma matched_indicator_cons : (indicator2 (greedyMatch E (g :: equalityExponent) A B a ≠ none) : F) =
    indicator2 (CanMatch E g A B a) + indicator2 (greedyMatch E equalityExponent (remainingLeft E g A B) (remainingRight E g A B) a ≠ none) := by
  by_cases c : CanMatch E g A B a
  · simp [greedy_match_cons_of_can_match c, greedy_match_tail_none_of_matched c, c]
  · simp [greedy_match_cons_of_cannot_match c, c]

lemma matched_pushforward_cons [Fintype J] (u : J → F) : maskedPushforward (fun _ => 1) (greedyMatch E (g :: equalityExponent) A B) u (some s) =
    indicator2 (CanMatch E g A B (g.symm s)) * u (g.symm s) +
      maskedPushforward (fun _ => 1) (greedyMatch E equalityExponent (remainingLeft E g A B) (remainingRight E g A B)) u (some s) := by
  rw [← sum_indicator_eq_mul_right (g.symm s) fun a => indicator2 (CanMatch E g A B a) * u a, maskedPushforward, maskedPushforward, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : CanMatch E g A B a
  · simp [greedy_match_cons_of_can_match c, greedy_match_tail_none_of_matched c, c, Equiv.eq_symm_apply]
  · simp [greedy_match_cons_of_cannot_match c, c]
end

lemma auxiliary_substitute_outputs {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → LaurentPoly}
    (h : ∀ k, hasSizeBound s fun x : ι ⊕ κ → F => indicator2 (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : hasSizeBound s' Φ) :
    hasSizeBound (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  hasGraphSizeBound.use (congr_fun2 (indicator_forall h) fun _ => boolIndicator_congr funext_iff) h'

lemma auxiliary_enabled_tag_equality {Label2 : Type} (L : Finset Label2) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → Label2 → F},
    DependsOnOneCoord o → DependsOnOneCoord a → DependsOnOneCoord b → (∀ t, DependsOnOneCoord (f · t)) → (∀ t, DependsOnOneCoord (f' · t)) →
    hasSizeBound (129 * #L + 1) fun x => indicator2 (o x = indicator2 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => congr_fun2 (atom_relation ho ha hb fun o a b => o = indicator2 (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.coord3 (.inr ())) (ha.reindex2 .inl) (hb.reindex2 .inl) (fun t => (hf t).reindex2 .inl)
      fun t => (hf' t).reindex2 .inl
    have step := circuit_four_input_pred (ι := ι ⊕ Unit) (ho.reindex2 .inl) (.coord3 (.inr ())) ((hf t).reindex2 .inl) ((hf' t).reindex2 .inl)
      fun o w c c' => o = w * indicator2 (c = c')
    refine (auxiliary_substitute_outputs (G := fun x _ => indicator2 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, indicator_mul, forall_mem_insert]
    exact congrArg (fun p => indicator2 (o x = indicator2 p)) (propext (by tauto))

variable {J Label2 Kv : Type} [Fintype J] [Fintype Label2] [Fintype Kv]

lemma auxiliary_greedy_match (equalityExponent : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → Label2 → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, DependsOnOneCoord (A · a)) → (∀ s, DependsOnOneCoord (B · s)) → (∀ a, DependsOnOneCoord (m · a)) →
    (∀ a t, DependsOnOneCoord (f · a t)) → (∀ s t, DependsOnOneCoord (f' · s t)) → (∀ a v, DependsOnOneCoord (u · a v)) → (∀ s v, DependsOnOneCoord (o · s v)) →
    hasSizeBound ((400 * equalityExponent.length + 1) * (card J * (card Label2 + card Kv + 1))) fun x =>
      indicator2 ((∀ a, m x a = indicator2 (greedyMatch (fun a s => ∀ t, f x a t = f' x s t) equalityExponent (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = maskedPushforward (fun _ => 1) (greedyMatch (fun a s => ∀ t, f x a t = f' x s t) equalityExponent (A x) (B x))
          (u x · v) (some s)) := by
  induction equalityExponent with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (indicator_and (indicator_forall fun a => atom_relation (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (indicator_forall fun p : J × Kv => atom_relation (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card Label2)]
    · simp [greedyMatch, maskedPushforward]
  | cons g equalityExponent ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have to_combined_input : ∀ {φ : (ι → F) → F}, DependsOnOneCoord φ →
        DependsOnOneCoord fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.reindex2 fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, DependsOnOneCoord fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .coord3 _
    have hChain3 := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .coord3 _) (fun _ => .coord3 _) (fun _ => .coord3 _)
      (fun a t => to_combined_input (hf a t)) (fun s t => to_combined_input (hf' s t)) (fun a v => to_combined_input (hu a v)) fun _ _ => .coord3 _
    have update := auxiliary_substitute_outputs (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact of_size_le (atom_relation (.coord3 _) (to_combined_input (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact of_size_le (atom_relation (.coord3 _) (to_combined_input (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact of_size_le (atom_relation (.coord3 _) (to_combined_input (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact circuit_four_input_pred (.coord3 _) (to_combined_input (ho s v)) (hh (g.symm s)) (to_combined_input (hu (g.symm s) v)) fun w c h y => w = c + h * y) hChain3
    have round := auxiliary_substitute_outputs (G := fun x a => indicator2 (CanMatch (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => congr_fun2 (auxiliary_enabled_tag_equality univ (.coord3 (.inr a)) ((hA a).reindex2 .inl) ((hB (g a)).reindex2 .inl)
        (fun t => (hf a t).reindex2 .inl) fun t => (hf' (g a) t).reindex2 .inl) fun x => by simp [CanMatch]) update
    refine round.mono ?_ fun x => boolIndicator_congr ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card Label2), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, matched_indicator_cons, matched_pushforward_cons, flip]
    rfl

end GreedyMatching

open GreedyMatching in
theorem exists_bounded_tag_matching : ∃ c, ∀ (J Label2 Kv : Type) [Fintype J] [Fintype Label2] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option Label2 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : Label2 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      hasSizeBound (c * q ^ 2 * card J * (card Label2 + card Kv + 1)) fun x : Bool × J × Option Label2 ⊕ J ⊕ Bool × J × Kv → F =>
        indicator2 ((∀ a, x (.inr (.inl a)) = indicator2 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = maskedPushforward (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J Label2 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := exists_hitting_permutations (J := J) q
  refine ⟨fun k => greedyMatch (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => greedy_match_injective, fun k a s => greedy_match_valid,
    fun k γ => ?_, ?_⟩
  · by_contra hundred_le_lam
    rw [not_or, not_le, not_le] at hundred_le_lam
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hundred_le_lam.1 hundred_le_lam.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, hSumEstimate3⟩ := mem_filter.1 hs
    refine unmatched_pair_avoided ?_ ?_ ?_ a3 hSumEstimate3 (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine of_size_le (auxiliary_greedy_match (List.ofFn g) (fun _ => .coord3 _) (fun _ => .coord3 _) (fun _ => .coord3 _) (fun _ _ => .coord3 _)
      (fun _ _ => .coord3 _) (fun _ _ => .coord3 _) fun _ _ => .coord3 _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end AuxiliaryTheory.SignedSumProduct
