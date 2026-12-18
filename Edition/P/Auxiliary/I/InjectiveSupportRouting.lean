/- Reading edition
Defines maskedPushforward, HasBoundedRouting, and HasShiftedRouting, lifts bounded
routing via shifts, composes shifted routings, and bounds output weight by color.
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

def maskedPushforward {J P : Type} [Fintype J] (S : J → F) (ν : J → P) (v : J → F) (p : P) : F :=
  ∑ j, indicator2 (S j = 1 ∧ ν j = p) * v j

namespace SupportRouting
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma masked_pushforward_eq_zero {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : maskedPushforward S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [bool_indicator_of_false fun e => h j e.1 e.2, zero_mul]

lemma masked_pushforward_at_image (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : maskedPushforward S ν v (ν j) = v j := by
  rw [maskedPushforward, Fintype.sum_eq_single j fun i hi => by rw [bool_indicator_of_false fun e => hi (h e.1 hj e.2), zero_mul]]
  simp [hj]

lemma pushforward_mask_eq_one_iff (h : Set.InjOn ν {j | S j = 1}) {p : P} : maskedPushforward S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  refine ⟨fun e => by_contra fun n => ?_, ?_⟩
  · rw [masked_pushforward_eq_zero fun j a b => n ⟨j, a, b⟩] at e
    exact zero_ne_one e
  · rintro ⟨j, hj, rfl⟩
    rw [masked_pushforward_at_image h hj, hj]

lemma masked_pushforward_comp (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    maskedPushforward (maskedPushforward S ν S) ν' (maskedPushforward S ν v) p = maskedPushforward S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, indicator2 (maskedPushforward S ν S q = 1 ∧ ν' q = p) * (indicator2 (S j = 1 ∧ ν j = q) * v j) =
      indicator2 (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [bool_indicator_of_false (p := _ ∧ ν j = q) fun e => hq e.2.symm]; simp]
    by_cases hj : S j = 1
    · simp [masked_pushforward_at_image h hj, hj]
    · simp [hj]
  conv_rhs => rw [maskedPushforward, ← sum_congr rfl fun j _ => key j, sum_comm]
  exact sum_congr rfl fun q _ => by rw [maskedPushforward.eq_1 S ν v, mul_sum]

lemma injOn_comp_pushforward_mask (h : Set.InjOn ν {j | S j = 1}) {ν' : P → P'} (h' : Set.InjOn ν' {p | maskedPushforward S ν S p = 1}) :
    Set.InjOn (fun j => ν' (ν j)) {j | S j = 1} := fun i hi j hj e =>
  h hi hj (h' ((pushforward_mask_eq_one_iff h).2 ⟨i, hi, rfl⟩) ((pushforward_mask_eq_one_iff h).2 ⟨j, hj, rfl⟩) e)
end

variable [Val]

def HasBoundedRouting (s : ℕ) (Kv : Type) {J P : Type} [Fintype J] (Good : (J → F) → Prop) (ν : (J → F) → J → P) : Prop :=
  (∀ S, Good S → Set.InjOn (ν S) {j | S j = 1}) ∧
  hasSizeBound s fun x : J ⊕ (J ⊕ P) × Kv → F => indicator2 (Good (fun j => x (.inl j)) ∧ ∀ p k, x (.inr (.inr p, k)) =
    maskedPushforward (fun j => x (.inl j)) (ν fun j => x (.inl j)) (fun j => x (.inr (.inl j, k))) p)

def HasShiftedRouting {T : ℕ} (s : ℕ) (Kv : Type) {Q Q' : Type} [Fintype Q] (Good : (BinaryVector T × Q → F) → Prop)
    (ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q') : Prop :=
  (∀ S, Good S → Set.InjOn (ν S) {p | S p = 1}) ∧
  hasTranslationInvariantSize s fun x : BinaryVector T → Q ⊕ (Q ⊕ Q') × Kv → F => indicator2 (Good (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k,
    x g (.inr (.inr q, k)) = maskedPushforward (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
      (fun p => x p.1 (.inr (.inl p.2, k))) (g, q))

variable {T s s' : ℕ} {Kv Q Q₁ Q₂ : Type} [Fintype Kv] [Fintype Q] [Fintype Q₁]

def shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BinaryVector T) (S : BinaryVector T × Q → F) (p : BinaryVector T × Q) : BinaryVector T × Q₁ :=
  (p.1 + sh (ν (fun q => S (p.1, q)) p.2), ν (fun q => S (p.1, q)) p.2)

omit [Val] in
lemma masked_pushforward_shift (ν : (Q → F) → Q → Q₁) (sh : Q₁ → BinaryVector T) (S v : BinaryVector T × Q → F) (g : BinaryVector T) (p : Q₁) :
    maskedPushforward S (shift ν sh S) v (g + sh p, p) =
      maskedPushforward (fun q => S (g, q)) (ν fun q => S (g, q)) (fun q => v (g, q)) p := by
  rw [maskedPushforward, Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => sum_eq_zero fun q _ => ?_]
  · refine sum_congr rfl fun q _ => congrArg (· * _) (bool_indicator_congr (and_congr_right fun _ => ?_))
    simp only [shift, Prod.mk.injEq]
    exact ⟨fun e => e.2, fun e => ⟨by rw [e], e⟩⟩
  · rw [bool_indicator_of_false, zero_mul]
    simp only [shift, Prod.mk.injEq]
    rintro ⟨-, e, rfl⟩
    exact hg (add_right_cancel e)

lemma HasBoundedRouting.shift {Good : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : HasBoundedRouting s Kv Good ν) (sh : Q₁ → BinaryVector T) :
    HasShiftedRouting s Kv (fun S => ∀ g, Good fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS p hp p' hp' e => ?_, ?_⟩
  · obtain ⟨g, q⟩ := p
    obtain ⟨g', q'⟩ := p'
    simp only [SupportRouting.shift, Prod.mk.injEq] at e
    obtain rfl : g = g' := add_right_cancel (e.2 ▸ e.1)
    exact congrArg _ (h.1 _ (hS g) hp hp' e.2)
  refine translated_mono_congr (translated_product_of_local (reindex_vars h.2 fun i => (i.elim (fun _ => 0) fun r => r.1.elim (fun _ => 0) sh, i))) le_rfl
    fun x => ?_
  simp only [prod_boolIndicator, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  refine bool_indicator_congr (and_congr_right fun _ => ⟨fun H g p k => ?_, fun H g p k => ?_⟩)
  · rw [H, masked_pushforward_shift]
  · rw [← sub_add_cancel g (sh p), H, masked_pushforward_shift]

lemma HasShiftedRouting.comp {G : (BinaryVector T × Q → F) → Prop} {ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q₁}
    {G' : (BinaryVector T × Q₁ → F) → Prop} {ν' : (BinaryVector T × Q₁ → F) → BinaryVector T × Q₁ → BinaryVector T × Q₂}
    (h : HasShiftedRouting s (Option Kv) G ν) (h' : HasShiftedRouting s' Kv G' ν') :
    HasShiftedRouting (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (maskedPushforward S (ν S) S))
      fun S p => ν' (maskedPushforward S (ν S) S) (ν S p) := by
  refine ⟨fun S hS => injOn_comp_pushforward_mask (h.1 S hS.1) (h'.1 _ hS.2), ?_⟩
  let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun q => .inl (.inl q)) fun r => r.1.elim
      (fun q => r.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun p => .inr (p, r.2)
  let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
    Sum.elim (fun p => .inr (p, none)) fun r => r.1.elim
      (fun p => .inr (p, some r.2)) fun p => .inl (.inr (.inr p, r.2))
  refine translated_mono_congr (translated_sum_aux (translated_mul (translated_comp_coordwise (f := fun y i => y (r₁ i)) h.2 fun _ => .coord3 _)
    (translated_comp_coordwise (f := fun y i => y (r₂ i)) h'.2 fun _ => .coord3 _))) (by simp) fun x => ?_
  simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, indicator_mul, Option.forall, Option.elim_none, Option.elim_some]
  generalize (fun p : BinaryVector T × Q => x p.1 (.inl p.2)) = S
  refine (Carry2.sum_indicator_of_unique (fun g b => maskedPushforward S (ν S) (b.2.elim S fun k p => x p.1 (.inr (.inl p.2, k))) (g, b.1))
    fun u => ⟨?_, ?_⟩).symm
  · rintro ⟨⟨g₁, m₁⟩, g₂, m₂⟩
    have e : (fun p : BinaryVector T × Q₁ => u p.1 (p.2, none)) = maskedPushforward S (ν S) S := funext fun p => (m₁ _ _).1
    refine ⟨funext₂ fun g b => ?_, ⟨g₁, e ▸ g₂⟩, fun g q k => ?_⟩
    · rcases b with ⟨p, _ | k⟩
      exacts [(m₁ g p).1, (m₁ g p).2 k]
    · rw [m₂, e, ← masked_pushforward_comp (h.1 S g₁)]
      exact congrArg (maskedPushforward _ _ · _) (funext fun p => (m₁ _ _).2 k)
  · rintro ⟨rfl, ⟨g₁, g₂⟩, m⟩
    exact ⟨⟨g₁, fun g p => ⟨rfl, fun _ => rfl⟩⟩, g₂, fun g q k => (m g q k).trans (masked_pushforward_comp (h.1 S g₁) _ _).symm⟩

lemma HasShiftedRouting.mono {G : (BinaryVector T × Q → F) → Prop} {ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q₂}
    (h : HasShiftedRouting s Kv G ν) (hs : s ≤ s') : HasShiftedRouting s' Kv G ν := ⟨h.1, local_rules.mono h.2 hs⟩

omit [Val] in
lemma shifted_weight_le_color_sum {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → BinaryVector T) {S : BinaryVector T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : BinaryVector T) :
    wt (fun p => maskedPushforward S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  refine (card_le_card (t := univ.biUnion fun d => image (ν fun q => S (g - ι d, q))
    {q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d}) fun p hp => ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => card_image_le))
  obtain ⟨⟨g', q⟩, a, e⟩ := (pushforward_mask_eq_one_iff h).1 (mem_filter.1 hp).2
  simp only [shift, Prod.mk.injEq] at e
  obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq (e.2 ▸ e.1)
  exact mem_biUnion.2 ⟨col p, mem_univ _, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, a, congrArg col e.2⟩, e.2⟩⟩

end SupportRouting
end
end AuxiliaryTheory.SignedSumProduct
