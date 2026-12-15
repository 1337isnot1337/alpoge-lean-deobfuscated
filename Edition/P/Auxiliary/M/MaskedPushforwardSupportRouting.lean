/- Reading edition
Defines masked pushforward of values along a map on active coordinates, proves
injectivity-based evaluation rules, and develops bounded routing predicates with shifting,
composition, monotonicity and a column-load estimate.
-/

module
public import P.Auxiliary.P.PairingInvolutionConsistency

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

namespace AuxiliaryResults9
section
variable {J P P' : Type} [Fintype J] [Fintype P] {S v : J → F} {ν : J → P}

lemma masked_pushforward_eq_zero {p : P} (h : ∀ j, S j = 1 → ν j ≠ p) : maskedPushforward S ν v p = 0 := by
  exact Finset.sum_eq_zero fun j _ => by rw [bool_indicator_of_false fun h' => h j h'.1 h'.2, zero_mul]

lemma masked_pushforward_at_image (h : Set.InjOn ν {j | S j = 1}) {j : J} (hj : S j = 1) : maskedPushforward S ν v (ν j) = v j := by
  unfold maskedPushforward
  rw [Fintype.sum_eq_single j fun i hi => by
    rw [bool_indicator_of_false fun h' => hi (h h'.1 hj h'.2), zero_mul], bool_indicator_of_true ⟨hj, rfl⟩, one_mul]

lemma pushforward_mask_eq_one_iff (h : Set.InjOn ν {j | S j = 1}) {p : P} : maskedPushforward S ν S p = 1 ↔ ∃ j, S j = 1 ∧ ν j = p := by
  constructor
  · intro h1
    by_contra hn
    simp only [not_exists, not_and] at hn
    rw [masked_pushforward_eq_zero hn] at h1
    exact zero_ne_one h1
  · rintro ⟨j, hj, rfl⟩
    exact (masked_pushforward_at_image h hj).trans hj

lemma masked_pushforward_comp (h : Set.InjOn ν {j | S j = 1}) (ν' : P → P') (p : P') :
    maskedPushforward (maskedPushforward S ν S) ν' (maskedPushforward S ν v) p = maskedPushforward S (fun j => ν' (ν j)) v p := by
  have key : ∀ j, ∑ q, indicator2 (maskedPushforward S ν S q = 1 ∧ ν' q = p) * (indicator2 (S j = 1 ∧ ν j = q) * v j) =
      indicator2 (S j = 1 ∧ ν' (ν j) = p) * v j := fun j => by
    rw [Fintype.sum_eq_single (ν j) fun q hq => by rw [bool_indicator_of_false (p := S j = 1 ∧ ν j = q) fun h' => hq h'.2.symm, zero_mul, mul_zero]]
    by_cases hj : S j = 1
    · rw [masked_pushforward_at_image h hj]; simp [hj]
    · simp [hj]
  calc maskedPushforward (maskedPushforward S ν S) ν' (maskedPushforward S ν v) p
      = ∑ q, indicator2 (maskedPushforward S ν S q = 1 ∧ ν' q = p) * ∑ j, indicator2 (S j = 1 ∧ ν j = q) * v j := rfl
    _ = ∑ j, ∑ q, indicator2 (maskedPushforward S ν S q = 1 ∧ ν' q = p) * (indicator2 (S j = 1 ∧ ν j = q) * v j) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => key j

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
  simp only [maskedPushforward]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single g fun g' hg => Finset.sum_eq_zero fun q _ => by
    rw [bool_indicator_of_false, zero_mul]
    rintro ⟨-, he⟩
    simp only [shift, Prod.mk.injEq] at he
    rw [he.2] at he
    exact hg (add_right_cancel he.1)]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * _) (bool_indicator_congr ?_)
  simp only [shift, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩

lemma HasBoundedRouting.shift {Good : (Q → F) → Prop} {ν : (Q → F) → Q → Q₁} (h : HasBoundedRouting s Kv Good ν) (sh : Q₁ → BinaryVector T) :
    HasShiftedRouting s Kv (fun S => ∀ g, Good fun q => S (g, q)) (shift ν sh) := by
  refine ⟨fun S hS => ?_, ?_⟩
  · rintro ⟨g₁, q₁⟩ h₁ ⟨g₂, q₂⟩ h₂ he
    simp only [AuxiliaryResults9.shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g₁ = g₂ := add_right_cancel e₁
    rw [h.1 _ (hS g₁) h₁ h₂ e₂]
  · have H := translated_product_of_local (T := T) (reindex_vars h.2 fun i : Q ⊕ (Q ⊕ Q₁) × Kv =>
      (Sum.elim (fun q => ((0 : BinaryVector T), Sum.inl q))
        (fun c => (c.1.elim (fun _ => 0) sh, Sum.inr c)) i : BinaryVector T × (Q ⊕ (Q ⊕ Q₁) × Kv)))
    refine translated_mono_congr H le_rfl fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, prod_boolIndicator]
    refine bool_indicator_congr ⟨fun ⟨hG, hO⟩ g => ⟨hG g, fun p k => ?_⟩, fun H => ⟨fun g => (H g).1, fun g q k => ?_⟩⟩
    · rw [hO, masked_pushforward_shift]
    · have e := (H (g - sh q)).2 q k
      rw [sub_add_cancel] at e
      rw [e]
      conv_rhs => rw [← sub_add_cancel g (sh q)]
      exact (masked_pushforward_shift ν sh (fun p => x p.1 (Sum.inl p.2)) (fun p => x p.1 (Sum.inr (Sum.inl p.2, k))) _ _).symm

lemma HasShiftedRouting.comp {G : (BinaryVector T × Q → F) → Prop} {ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q₁}
    {G' : (BinaryVector T × Q₁ → F) → Prop} {ν' : (BinaryVector T × Q₁ → F) → BinaryVector T × Q₁ → BinaryVector T × Q₂}
    (h : HasShiftedRouting s (Option Kv) G ν) (h' : HasShiftedRouting s' Kv G' ν') :
    HasShiftedRouting (card Q₁ * (card Kv + 1) + (s + s')) Kv (fun S => G S ∧ G' (maskedPushforward S (ν S) S))
      fun S p => ν' (maskedPushforward S (ν S) S) (ν S p) := by
  refine ⟨fun S ⟨hG, hG'⟩ => ?_, ?_⟩
  · intro p₁ h₁ p₂ h₂ he
    have a₁ : maskedPushforward S (ν S) S (ν S p₁) = 1 := (masked_pushforward_at_image (h.1 S hG) h₁).trans h₁
    have a₂ : maskedPushforward S (ν S) S (ν S p₂) = 1 := (masked_pushforward_at_image (h.1 S hG) h₂).trans h₂
    exact h.1 S hG h₁ h₂ (h'.1 _ hG' a₁ a₂ he)
  · let r₁ : Q ⊕ (Q ⊕ Q₁) × Option Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q => .inl (.inl q)) fun c =>
        c.1.elim (fun q => c.2.elim (.inl (.inl q)) fun k => .inl (.inr (.inl q, k))) fun q₁ => .inr (q₁, c.2)
    let r₂ : Q₁ ⊕ (Q₁ ⊕ Q₂) × Kv → (Q ⊕ (Q ⊕ Q₂) × Kv) ⊕ Q₁ × Option Kv :=
      Sum.elim (fun q₁ => .inr (q₁, none)) fun c =>
        c.1.elim (fun q₁ => .inr (q₁, some c.2)) fun q₂ => .inl (.inr (.inr q₂, c.2))
    have H := translated_sum_aux (B := Q₁ × Option Kv)
      (translated_mul (translated_comp_coordwise h.2 (f := fun z i => z (r₁ i)) fun i => ⟨r₁ i, id, fun _ => rfl⟩)
        (translated_comp_coordwise h'.2 (f := fun z i => z (r₂ i)) fun i => ⟨r₂ i, id, fun _ => rfl⟩))
    refine translated_mono_congr H (le_of_eq (by rw [Fintype.card_prod, Fintype.card_option])) fun x => ?_
    simp only [r₁, r₂, Sum.elim_inl, Sum.elim_inr, ← bool_indicator_and]
    refine (Carry2.sum_indicator_eq_mul (fun g (c : Q₁ × Option Kv) => maskedPushforward (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) fun b => ?_).symm
    constructor
    · rintro ⟨⟨hG, hb⟩, hG', hO⟩
      have hb' : b = (fun g (c : Q₁ × Option Kv) => maskedPushforward (fun p => x p.1 (Sum.inl p.2))
      (ν fun p => x p.1 (Sum.inl p.2)) (fun p => c.2.elim (x p.1 (Sum.inl p.2)) fun k => x p.1 (Sum.inr (Sum.inl p.2, k)))
      (g, c.1)) := funext fun g => funext fun c => by
        rw [hb]; rcases c with ⟨q, _ | k⟩ <;> rfl
      subst hb'
      simp only [Option.elim, Prod.mk.eta] at hG' hO
      refine ⟨rfl, ⟨hG, hG'⟩, fun g q k => ?_⟩
      rw [hO, masked_pushforward_comp (h.1 _ hG)]
    · rintro ⟨rfl, ⟨hG, hG'⟩, hO⟩
      refine ⟨⟨hG, fun g q o => by cases o <;> rfl⟩, ?_, fun g q k => ?_⟩
      · simpa only [Option.elim, Prod.mk.eta] using hG'
      · simp only [Option.elim, Prod.mk.eta]
        rw [hO, masked_pushforward_comp (h.1 _ hG)]

lemma HasShiftedRouting.mono {G : (BinaryVector T × Q → F) → Prop} {ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q₂}
    (h : HasShiftedRouting s Kv G ν) (hs : s ≤ s') : HasShiftedRouting s' Kv G ν := by
  exact ⟨h.1, translated_mono_congr h.2 hs fun _ => rfl⟩

omit [Val] in
lemma shifted_weight_le_color_sum {D : Type} [Fintype D] {ν : (Q → F) → Q → Q₁} (col : Q₁ → D) (ι : D → BinaryVector T) {S : BinaryVector T × Q → F}
    (h : Set.InjOn (shift ν (fun p => ι (col p)) S) {p | S p = 1}) (g : BinaryVector T) :
    wt (fun p => maskedPushforward S (shift ν (fun p => ι (col p)) S) S (g, p)) ≤
      ∑ d, #{q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} := by
  have hsub : ({p | maskedPushforward S (shift ν (fun p => ι (col p)) S) S (g, p) = 1} : Finset Q₁) ⊆
      Finset.univ.biUnion fun d => ({q | S (g - ι d, q) = 1 ∧ col (ν (fun q => S (g - ι d, q)) q) = d} : Finset Q).image
        (ν fun q => S (g - ι d, q)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pushforward_mask_eq_one_iff h] at hp
    obtain ⟨⟨g', q⟩, hq, he⟩ := hp
    simp only [shift, Prod.mk.injEq] at he
    obtain ⟨e₁, e₂⟩ := he
    rw [e₂] at e₁
    obtain rfl : g' = g - ι (col p) := eq_sub_of_add_eq e₁
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    exact ⟨col p, q, ⟨hq, by rw [e₂]⟩, e₂⟩
  unfold wt
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun d _ => Finset.card_image_le

end AuxiliaryResults9
end
end AuxiliaryTheory.SignedSumProduct
