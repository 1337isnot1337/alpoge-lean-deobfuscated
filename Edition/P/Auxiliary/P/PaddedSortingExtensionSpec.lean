/- Reading edition
Extends layered data with padding rows carrying binary-encoded indices, sorts each block
and then globally, and shows the result preserves key consistency and propagates interval
consistency.
-/

module

public import P.Auxiliary.S.SortingPermutationGraphReduction
public import P.Auxiliary.K.KeyConsistencyViaLastActiveRow

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma toLex_lt_toLex_iff {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  exact Prod.Lex.toLex_lt_toLex

private lemma exists_eq_to_lex {α : Type} (u : Lex α) : ∃ s, u = toLex s := ⟨_, (toLex_ofLex u).symm⟩

lemma eq_last_of_sorted_block {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : HasLocalProductExpansion f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra hNonzero
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) ((toLex_lt_toLex_iff _ _ _ _).2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e => hNonzero (e ▸ rfl)⟩))).resolve_right (hNonzero ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := exists_eq_to_lex (σ.symm (toLex (c, j)))
    rw [Equiv.symm_apply_eq, eq_comm] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [toLex_lt_toLex_iff] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hσ using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e =>
    congrArg Prod.snd (toLex.injective ((hσ j).symm.trans (e ▸ hσ j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev KeyPayloadIndex (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev Place2 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev Control (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev LayeredIndex (G B β : ℕ) := Control G B ×ₗ Fin (β + 1)

def decodeEntry (r : Fin L) (v : KeyPayloadIndex L h Kv → F) : ℕ := binaryEncode fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → KeyPayloadIndex L h Kv → F} {Y : I' → KeyPayloadIndex L h Kv → F} {src : I' → I}

lemma consistency_iff_of_cover (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    IsKeyConsistent Y ↔ IsKeyConsistent X := by
  constructor
  · intro c p q hp hq ht
    obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at hp hq ht ⊢
    exact c p' q' hp hq ht
  · intro c p q hp hq ht
    have e := h1 p hp
    have e' := h1 q hq
    simp only [e, e'] at hp hq ht ⊢
    exact c _ _ hp hq ht

lemma interval_property_of_sorted [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      decodeEntry r (Y p) ≤ decodeEntry r (Y q) ∧ (decodeEntry r (Y p) = decodeEntry r (Y q) → src p < src q))
    (c : ActiveFibersConvex (r.1 + 1 ≤ ·.1.1) X) : ActiveFibersConvex (r.1 ≤ ·.1.1) Y := by
  intro p q u hPRelation hQRelation hp hq hu e ⟨t, b⟩ ht
  have hDigitEq : decodeEntry r (Y p) = decodeEntry r (Y u) := congrArg binaryEncode (funext fun b => e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q hPRelation hp hq
  obtain ⟨d2, s2⟩ := h2 q u hQRelation hq hu
  have dpq : decodeEntry r (Y p) = decodeEntry r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (binaryEncode_injective dpq) b
  · have a1 := s1 dpq
    have a2 := s2 (by omega)
    simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ a1 a2 hp hq hu (fun t ht => e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma succ_le_pow_add_succ : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (g : Fin (G + 1)) (y : Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => binaryDecode h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma dependsOnOneCoord_extended (g : Fin (G + 1)) (y : Place2 (2 ^ h + B) β × KeyPayloadIndex L h Kv) : DependsOnOneCoord (ext · g y) := by
  unfold ext; exact DependsOnOneCoord.dite2 (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.const _

lemma extended_apply_low (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE succ_le_pow_add_succ b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma extended_apply_high (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => binaryDecode h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma binaryDigit_ext_padding_row (r : Fin L) (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    decodeEntry r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  unfold decodeEntry
  simp only [Function.curry, extended_apply_high x g b j _ o, Sum.elim_inl]
  exact binaryEncode_binaryDecode hb

structure SlotIndex2 (r : Fin L) (x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (Place2 (2 ^ h + B) β))
    (a : Control G (2 ^ h + B) → Fin (β + 1) → KeyPayloadIndex L h Kv → F) (ρ : Equiv.Perm (Control G (2 ^ h + B))) :
    Prop where
  hσ : ∀ g, HasLocalProductExpansion (fun p => decodeEntry r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : HasLocalProductExpansion (fun u => decodeEntry r (a u (.last β))) ρ

namespace SlotIndex2
variable {r : Fin L} {x : LayeredIndex G B β × KeyPayloadIndex L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (Place2 (2 ^ h + B) β)}
  {a : Control G (2 ^ h + B) → Fin (β + 1) → KeyPayloadIndex L h Kv → F} {ρ : Equiv.Perm (Control G (2 ^ h + B))}
  (P : SlotIndex2 r x σ a ρ)
include P

lemma to_combined_input {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE succ_le_pow_add_succ c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ : ∃ q, σ g (toLex (b, i)) = toLex q := ⟨_, (toLex_ofLex _).symm⟩
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs⟩
  · simp [Function.curry, hs, extended_apply_high x g b' j _ (show B < b'.1 by omega)] at o

lemma rank_eq_last_of_active {u i} (o : a u i (.inr none) = 1) : decodeEntry r (a u i) = decodeEntry r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := exists_eq_to_lex u
  obtain ⟨c, j, hc⟩ := P.to_combined_input o
  have hd : decodeEntry r (a (toLex (g, b)) i) < 2 ^ h := binaryEncode_lt_two_pow _
  rw [P.ha, P.ha]
  rw [P.ha] at hd
  refine eq_last_of_sorted_block (P.hσ g) b i ⟨B + 1 + decodeEntry r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' => ?_) fun j' => ?_
  · have := c.2
    refine lt_of_eq_of_lt hc ((toLex_lt_toLex_iff _ _ _ _).2 (.inl ?_))
    simp only [Fin.lt_iff_val_lt_val, Fin.coe_castLE]
    omega
  · refine (binaryDigit_ext_padding_row r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma order {p q : LayeredIndex G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : decodeEntry r (a (ρ p.1) p.2) < decodeEntry r (a (ρ q.1) q.2) ∨
      decodeEntry r (a (ρ p.1) p.2) = decodeEntry r (a (ρ q.1) q.2) ∧
        toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := exists_eq_to_lex p
  obtain ⟨⟨v, j⟩, rfl⟩ := exists_eq_to_lex q
  rw [P.rank_eq_last_of_active a1, P.rank_eq_last_of_active a2]
  rcases (toLex_lt_toLex_iff u v i j).1 l with l | ⟨rfl, m⟩
  · rcases P.hρ u v l with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, (toLex_lt_toLex_iff _ _ _ _).2 (.inl h')⟩
  · exact .inr ⟨rfl, (toLex_lt_toLex_iff _ _ _ _).2 (.inr ⟨rfl, m⟩)⟩

lemma lineDiagonalTensor : ∃ src : Control G (2 ^ h + B) → Fin (β + 1) → LayeredIndex G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → decodeEntry r (a u i) = decodeEntry r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.to_combined_input o
  refine ⟨fun u i => toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o => ?_, fun u i v j ou hVIndex hd l => ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := exists_eq_to_lex u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, extended_apply_low]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := exists_eq_to_lex u
  obtain ⟨⟨g', b'⟩, rfl⟩ := exists_eq_to_lex v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [toLex_lt_toLex_iff, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hσ g (toLex (b, i)) (toLex (b', j))
      ((toLex_lt_toLex_iff _ _ _ _).2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    rw [P.ha, P.ha, hcj _ _ _ ou, hcj _ _ _ hVIndex] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ hVIndex] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases (toLex_lt_toLex_iff _ _ _ _).1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

lemma jet_block_map_eq_top (p : LayeredIndex G B β) : ∃ u : LayeredIndex G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨⟨q, i⟩, rfl⟩ := exists_eq_to_lex p
  obtain ⟨⟨g, b⟩, rfl⟩ := exists_eq_to_lex q
  obtain ⟨⟨b', i'⟩, e⟩ := exists_eq_to_lex ((σ g).symm (toLex (Fin.castLE succ_le_pow_add_succ b, i)))
  rw [Equiv.symm_apply_eq, eq_comm] at e
  refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t => ?_⟩
  show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
  simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, extended_apply_low]

theorem spec : (IsKeyConsistent (fun p : LayeredIndex G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ IsKeyConsistent x.curry) ∧
    (ActiveFibersConvex (r.1 + 1 ≤ ·.1.1) x.curry →
      ActiveFibersConvex (r.1 ≤ ·.1.1) fun p : LayeredIndex G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.lineDiagonalTensor
  refine ⟨consistency_iff_of_cover (fun p o => h1 _ _ o) P.jet_block_map_eq_top,
    interval_property_of_sorted r (fun p o => h1 _ _ o) fun p q l hPCondition hQCondition => ?_⟩
  rcases P.order l hPCondition hQCondition with d | ⟨d, d'⟩
  · exact ⟨d.le, fun e => absurd e d.ne⟩
  · exact ⟨d.le, fun _ => h2 _ _ _ _ hPCondition hQCondition d d'⟩
end SlotIndex2

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
