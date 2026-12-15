/- Reading edition
Defines greedy matching along a list of permutations, proves validity, injectivity and
avoidance properties, and builds bounded-size gadgets computing matched indicators and
pushed-forward values, yielding an existential matching construction.
-/

module

public import P.Auxiliary.R.RoutingSizeArithmeticAndConstruction
public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

namespace LinearCounting
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def CanMatch (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def remainingLeft (a : J) : F := A a + indicator2 (CanMatch E g A B a)
def remainingRight (s : J) : F := B s + indicator2 (CanMatch E g A B (g.symm s))
def greedyMatch : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: perms, A, B, a =>
    if CanMatch E g A B a then some (g a) else greedyMatch perms (remainingLeft E g A B) (remainingRight E g A B) a

variable {E g A B} {perms : List (Equiv.Perm J)} {a a' s : J}

lemma remaining_left_eq_one_iff : remainingLeft E g A B a = 1 ↔ A a = 1 ∧ ¬ CanMatch E g A B a := by
  by_cases h : CanMatch E g A B a <;> simp [remainingLeft, h]
  all_goals simp [h.1]

lemma remaining_right_eq_one_iff : remainingRight E g A B s = 1 ↔ B s = 1 ∧ ¬ CanMatch E g A B (g.symm s) := by
  by_cases h : CanMatch E g A B (g.symm s) <;> simp [remainingRight, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma greedy_match_cons_of_can_match (h : CanMatch E g A B a) : greedyMatch E (g :: perms) A B a = some (g a) := by simp [greedyMatch, h]
lemma greedy_match_cons_of_cannot_match (h : ¬ CanMatch E g A B a) :
    greedyMatch E (g :: perms) A B a = greedyMatch E perms (remainingLeft E g A B) (remainingRight E g A B) a := by simp [greedyMatch, h]

lemma greedy_match_valid (h : greedyMatch E perms A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction perms generalizing A B with
  | nil => simp [greedyMatch] at h
  | cons g perms ih =>
    by_cases hh : CanMatch E g A B a
    · rw [greedy_match_cons_of_can_match hh] at h; cases h; exact hh
    · rw [greedy_match_cons_of_cannot_match hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(remaining_left_eq_one_iff.1 h1).1, (remaining_right_eq_one_iff.1 h2).1, h3⟩

lemma greedy_match_tail_none_of_matched (h : CanMatch E g A B a) : greedyMatch E perms (remainingLeft E g A B) (remainingRight E g A B) a = none := by
  rcases e : greedyMatch E perms (remainingLeft E g A B) (remainingRight E g A B) a with _ | s
  · rfl
  · exact ((remaining_left_eq_one_iff.1 (greedy_match_valid e).1).2 h).elim

lemma greedy_match_injective (h : greedyMatch E perms A B a = some s) (h' : greedyMatch E perms A B a' = some s) : a = a' := by
  induction perms generalizing A B with
  | nil => simp [greedyMatch] at h
  | cons g perms ih =>
    by_cases ha : CanMatch E g A B a <;> by_cases ha' : CanMatch E g A B a'
    · rw [greedy_match_cons_of_can_match ha] at h; rw [greedy_match_cons_of_can_match ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [greedy_match_cons_of_can_match ha] at h; cases h; rw [greedy_match_cons_of_cannot_match ha'] at h'
      exact ((remaining_right_eq_one_iff.1 (greedy_match_valid h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [greedy_match_cons_of_can_match ha'] at h'; cases h'; rw [greedy_match_cons_of_cannot_match ha] at h
      exact ((remaining_right_eq_one_iff.1 (greedy_match_valid h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [greedy_match_cons_of_cannot_match ha] at h; rw [greedy_match_cons_of_cannot_match ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma unmatched_pair_avoided (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : greedyMatch E perms A B a = none)
    (h' : ∀ a', greedyMatch E perms A B a' ≠ some s) : ∀ g ∈ perms, g a ≠ s := by
  induction perms generalizing A B with
  | nil => simp
  | cons g perms ih =>
    have hn : ¬ CanMatch E g A B a := fun hh => by rw [greedy_match_cons_of_can_match hh] at h; cases h
    rw [greedy_match_cons_of_cannot_match hn] at h
    have hs' : ¬ CanMatch E g A B (g.symm s) := fun hh =>
      h' (g.symm s) (by rw [greedy_match_cons_of_can_match hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold CanMatch; exact ⟨ha, hs, e⟩)
    · refine ih (A := remainingLeft E g A B) (B := remainingRight E g A B) (remaining_left_eq_one_iff.2 ⟨ha, hn⟩)
        (remaining_right_eq_one_iff.2 ⟨hs, hs'⟩) h (fun a' q => ?_) g' hg'
      by_cases ha' : CanMatch E g A B a'
      · rw [greedy_match_tail_none_of_matched ha'] at q; cases q
      · exact h' a' (by rw [greedy_match_cons_of_cannot_match ha']; exact q)

lemma matched_indicator_cons : (indicator2 (greedyMatch E (g :: perms) A B a ≠ none) : F) =
    indicator2 (CanMatch E g A B a) + indicator2 (greedyMatch E perms (remainingLeft E g A B) (remainingRight E g A B) a ≠ none) := by
  by_cases hh : CanMatch E g A B a <;> simp [greedy_match_cons_of_can_match, greedy_match_cons_of_cannot_match, greedy_match_tail_none_of_matched, hh]

lemma matched_pushforward_cons [Fintype J] (u : J → F) : maskedPushforward (fun _ => 1) (greedyMatch E (g :: perms) A B) u (some s) =
    indicator2 (CanMatch E g A B (g.symm s)) * u (g.symm s) +
      maskedPushforward (fun _ => 1) (greedyMatch E perms (remainingLeft E g A B) (remainingRight E g A B)) u (some s) := by
  simp only [maskedPushforward]
  rw [← sum_indicator_eq_mul_right (g.symm s) fun j => (indicator2 (CanMatch E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : CanMatch E g A B j <;> simp [greedy_match_cons_of_can_match, greedy_match_cons_of_cannot_match, greedy_match_tail_none_of_matched, hh, Equiv.eq_symm_apply]
end

lemma auxiliary_substitute_outputs {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → LaurentPoly}
    (h : ∀ k, hasSizeBound s fun x : ι ⊕ κ → F => indicator2 (x (.inr k) = G (fun i => x (.inl i)) k))
    (h' : hasSizeBound s' Φ) : hasSizeBound (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) := by
  exact hasGraphSizeBound.use (g := G) (congr_fun2 (indicator_forall h) fun _ => bool_indicator_congr funext_iff) h'

lemma auxiliary_enabled_tag_equality {Index10 : Type} (L : Finset Index10) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → Index10 → F}, DependsOnOneCoord o → DependsOnOneCoord a → DependsOnOneCoord b → (∀ t, DependsOnOneCoord (f · t)) → (∀ t, DependsOnOneCoord (f' · t)) →
    hasSizeBound (129 * #L + 1) fun x => indicator2 (o x = indicator2 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (atom_relation ho ha hb fun o a b => o = indicator2 (a = 1 ∧ b = 1)).mono (by simp)
      fun x => bool_indicator_congr (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (auxiliary_substitute_outputs (κ := Unit) (G := fun x _ => indicator2 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ => ih (DependsOnOneCoord.coord3 _) (ha.reindex2 Sum.inl) (hb.reindex2 Sum.inl) (fun t => (hf t).reindex2 Sum.inl)
        fun t => (hf' t).reindex2 Sum.inl)
      (circuit_four_input_pred (ho.reindex2 Sum.inl) (DependsOnOneCoord.coord3 (.inr ())) ((hf t).reindex2 Sum.inl) ((hf' t).reindex2 Sum.inl)
        fun o w c c' => o = w * indicator2 (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, indicator_mul]
    congr 2
    exact bool_indicator_congr (by rw [forall_mem_insert]; tauto)

variable {J Index10 Kv : Type} [Fintype J] [Fintype Index10] [Fintype Kv]

lemma auxiliary_greedy_match (perms : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → Index10 → F} {u o : (ι → F) → J → Kv → F}, (∀ a, DependsOnOneCoord (A · a)) →
    (∀ s, DependsOnOneCoord (B · s)) → (∀ a, DependsOnOneCoord (m · a)) → (∀ a t, DependsOnOneCoord (f · a t)) → (∀ s t, DependsOnOneCoord (f' · s t)) →
    (∀ a v, DependsOnOneCoord (u · a v)) → (∀ s v, DependsOnOneCoord (o · s v)) →
    hasSizeBound ((400 * perms.length + 1) * (card J * (card Index10 + card Kv + 1))) fun x =>
      indicator2 ((∀ a, m x a = indicator2 (greedyMatch (fun a s => ∀ t, f x a t = f' x s t) perms (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          maskedPushforward (fun _ => 1) (greedyMatch (fun a s => ∀ t, f x a t = f' x s t) perms (A x) (B x)) (u x · v)
            (some s)) := by
  induction perms with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (indicator_and (indicator_forall fun a => atom_relation (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (indicator_forall fun s => indicator_forall fun v => atom_relation (ho s v) (ho s v) (ho s v) fun c _ _ => c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card Index10)])
      fun x => by simp [greedyMatch, maskedPushforward]
  | cons g perms ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (auxiliary_substitute_outputs (κ := J)
      (G := fun x a => indicator2 (CanMatch (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => congr_fun2 (auxiliary_enabled_tag_equality univ (DependsOnOneCoord.coord3 (Sum.inr a))
        ((hA a).reindex2 Sum.inl) ((hB (g a)).reindex2 Sum.inl) (fun t => (hf a t).reindex2 Sum.inl)
        fun t => (hf' (g a) t).reindex2 Sum.inl) fun x => by simp [CanMatch])
      (auxiliary_substitute_outputs (s := 128) (G := fun (y : ι ⊕ J → F) => let x := fun i => y (.inl i)
          Sum.elim (Sum.elim (fun a => A x a + y (.inr a)) fun s => B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a => m x a + y (.inr a)) fun p : J × Kv =>
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k => ?_) (ih (fun a => DependsOnOneCoord.coord3 (.inr (.inl (.inl a))))
          (fun s => DependsOnOneCoord.coord3 (.inr (.inl (.inr s))))
          (fun a => DependsOnOneCoord.coord3 (.inr (.inr (.inl a)))) (fun a t => ((hf a t).reindex2 Sum.inl).reindex2 Sum.inl)
          (fun s t => ((hf' s t).reindex2 Sum.inl).reindex2 Sum.inl)
          (fun a v => ((hu a v).reindex2 Sum.inl).reindex2 Sum.inl)
          fun s v => DependsOnOneCoord.coord3 (.inr (.inr (.inr (s, v))))))).mono ?_ fun x => ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact of_size_le (atom_relation (DependsOnOneCoord.coord3 _) (((hA a).reindex2 Sum.inl).reindex2 Sum.inl) (DependsOnOneCoord.coord3 _)
          fun c a h => c = a + h) (by norm_num)
      · exact of_size_le (atom_relation (DependsOnOneCoord.coord3 _) (((hB s).reindex2 Sum.inl).reindex2 Sum.inl) (DependsOnOneCoord.coord3 _)
          fun c b h => c = b + h) (by norm_num)
      · exact of_size_le (atom_relation (DependsOnOneCoord.coord3 _) (((hm a).reindex2 Sum.inl).reindex2 Sum.inl) (DependsOnOneCoord.coord3 _)
          fun c a h => c = a + h) (by norm_num)
      · exact circuit_four_input_pred (DependsOnOneCoord.coord3 _) (((ho s v).reindex2 Sum.inl).reindex2 Sum.inl) (DependsOnOneCoord.coord3 _)
          (((hu (g.symm s) v).reindex2 Sum.inl).reindex2 Sum.inl) fun c o h w => c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card Index10), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine bool_indicator_congr (and_congr (forall_congr' fun a => ?_)
        (forall_congr' fun s => forall_congr' fun v => ?_))
      · rw [matched_indicator_cons]; exact key _ _ _
      · rw [matched_pushforward_cons]; exact key _ _ _

end LinearCounting

open LinearCounting in
theorem exists_bounded_tag_matching : ∃ c, ∀ (J Index10 Kv : Type) [Fintype J] [Fintype Index10] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option Index10 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : Index10 → F),
        q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤
          card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤
          card J) ∧
      hasSizeBound (c * q ^ 2 * card J * (card Index10 + card Kv + 1))
        fun x : Bool × J × Option Index10 ⊕ J ⊕ Bool × J × Kv → F =>
        indicator2 ((∀ a, x (.inr (.inl a)) = indicator2 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = maskedPushforward (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J Index10 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := exists_hitting_permutations (J := J) q
  refine ⟨fun k => greedyMatch (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) (fun s => k (true, s, none)), fun k a b s h h' => greedy_match_injective h h',
    fun k a s h => greedy_match_valid h, fun k γ => ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact unmatched_pair_avoided (a := a) (s := g r a) ha.1
      hs.1 (fun t => (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card Index10 + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (auxiliary_greedy_match (ι := Bool × J × Option Index10 ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a => DependsOnOneCoord.coord3 (.inl (false, a, none))) (fun s => DependsOnOneCoord.coord3 (.inl (true, s, none)))
      (fun a => DependsOnOneCoord.coord3 (.inr (.inl a))) (fun a t => DependsOnOneCoord.coord3 (.inl (false, a, some t)))
      (fun s t => DependsOnOneCoord.coord3 (.inl (true, s, some t))) (fun a v => DependsOnOneCoord.coord3 (.inr (.inr (false, a, v))))
      fun s v => DependsOnOneCoord.coord3 (.inr (.inr (true, s, v)))).mono ?_ fun _ => rfl
    rw [List.length_ofFn]; nlinarith

end
end AuxiliaryTheory.SignedSumProduct
