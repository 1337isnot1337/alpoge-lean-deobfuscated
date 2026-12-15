/- Reading edition
Uses successive permutations to match opposite roles, bounds the unmatched sets under a
mixing hypothesis, and encodes agreement on active keys as equality along a permutation.
-/

module

public import P.Auxiliary.P.PermutationCertificatesAndBoxConsistency

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma dependency_bound_family {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, DependsOnAtMost A (φ k)) :
    DependsOnAtMost (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def survives : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => survives r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ survives r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ survives r ((g r)⁻¹ j))
lemma survives_of_le {r r' j} (h : r ≤ r') : survives g ty r' j → survives g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma role_survival_dependency_bound {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, DependsOnAtMost 2 (ty · j)) (r j) :
    DependsOnAtMost (2 * 6 ^ r) fun x => (ty x j, survives g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).eq_zero_of_zsmul_eq_zero (DependsOnAtMost.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).eq_zero_of_zsmul_eq_zero ((i (g r j)).eq_zero_of_zsmul_eq_zero (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def permutationWithLastIdentity (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def selectedAt (y : J) (r : Fin (D + 1)) : Prop := ty ((permutationWithLastIdentity g D r)⁻¹ y) false ∧ survives g ty r ((permutationWithLastIdentity g D r)⁻¹ y) ∧ survives g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma selected_endpoints_do_not_survive {y r r'} (h : selectedAt g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ survives g ty r' y ∧ ¬ survives g ty r' ((permutationWithLastIdentity g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [selectedAt, permutationWithLastIdentity, n, ite_false] at h ⊢
  exact ⟨fun f => (survives_of_le _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (survives_of_le _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma selection_round_unique {y y' r r'} (h : selectedAt g ty D y r) (h' : selectedAt g ty D y' r')
    (e : y = y' ∨ (permutationWithLastIdentity g D r)⁻¹ y = (permutationWithLastIdentity g D r')⁻¹ y') : r = r' := by
  have := selected_endpoints_do_not_survive h (r' := r') (l' := r'.is_le); have := selected_endpoints_do_not_survive h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma exists_selection_of_not_surviving {j r} (l : r ≤ D) (h : ¬ survives g ty r j) :
    ∃ s, ty j false ∧ selectedAt g ty D (permutationWithLastIdentity g D s j) s ∨ ty j true ∧ selectedAt g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : survives g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [selectedAt, permutationWithLastIdentity, (Nat.lt_of_succ_le l).ne, q, survives] at h ⊢; grind⟩
    · exact i (by omega) q
end
def selectionMatrix {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {CodeBit : Type} [Fintype CodeBit] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : CodeBit ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ CodeBit) → F)

def hasActiveRole (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def HasMatchingWitness (y : J) : Prop := ∃ s, selectedAt g (hasActiveRole c) D y s
def selectedSource (y : J) : J := if h : HasMatchingWitness g D c y then (permutationWithLastIdentity g D h.choose)⁻¹ y else y
def toFinsupp2 (b : Bool) (y : J) : Prop := cond b (selectedAt g (hasActiveRole c) D y (.last D)) (hasActiveRole c y true ∧ ¬ ∃ s, selectedAt g (hasActiveRole c) D y s)
def extendedKey (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def routedValue (v : J → F) (b : Bool) (y : J) : F :=
  cond b (indicator2 (hasActiveRole c y true) * v y) (selectionMatrix (selectedAt g (hasActiveRole c) D y) fun s => v ((permutationWithLastIdentity g D s)⁻¹ y))
def permutationTags (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (indicator2 (hasActiveRole c y true ∨ toFinsupp2 g D c true y)) fun i => Fin.cases (motive := fun _ => F) (indicator2 (toFinsupp2 g D c i.1 y))
    (fun j => if toFinsupp2 g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else routedValue g D c (extendedKey e₄ c · j) i.1 y) i.2
def unmatchedRankBits (n : ℕ) (b : Bool) (y : J) : Fin n → F := binaryDecode n (growthRate (toFinsupp2 g D c b) y)

variable {g D c}
lemma false_role_excludes_true {y} (a : hasActiveRole c y false) : ¬ hasActiveRole c y true := fun b => by simpa using a.2.symm.trans b.2
lemma selectedSource_has_false_role {y} (h : HasMatchingWitness g D c y) : hasActiveRole c (selectedSource g D c y) false := by
  simp only [selectedSource, dif_pos h]; exact h.choose_spec.1
lemma selectedSource_injective_on_selected {y z} (h : HasMatchingWitness g D c y) (h' : HasMatchingWitness g D c z) (e : selectedSource g D c y = selectedSource g D c z) : y = z := by
  simp only [selectedSource, dif_pos h, dif_pos h'] at e
  rw [selection_round_unique h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma exists_selected_of_false_role {x} (h : hasActiveRole c x false) : ∃ y, HasMatchingWitness g D c y ∧ selectedSource g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, selectedAt g (hasActiveRole c) D (permutationWithLastIdentity g D s x) s := by
    by_cases f : survives g (hasActiveRole c) D x
    · exact ⟨.last D, by simp [selectedAt, permutationWithLastIdentity, h, f]⟩
    · exact (exists_selection_of_not_surviving le_rfl f).imp fun s k => (k.resolve_right fun k => false_role_excludes_true h k.1).2
  have k' : HasMatchingWitness g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [selectedSource, dif_pos k', selection_round_unique k'.choose_spec k (.inl rfl)]; simp⟩
lemma routedValue_false (v : J → F) (y) : routedValue g D c v false y = if HasMatchingWitness g D c y then v (selectedSource g D c y) else 0 := by
  by_cases h : HasMatchingWitness g D c y
  · rw [if_pos h, selectedSource, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma routedValue_true (v : J → F) (y) : routedValue g D c v true y = if hasActiveRole c y true then v y else 0 := by
  by_cases t : hasActiveRole c y true <;> simp [routedValue, t]
lemma unmatched_true_iff (y) : toFinsupp2 g D c true y ↔ HasMatchingWitness g D c y ∧ ¬ hasActiveRole c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, false_role_excludes_true (by simpa [permutationWithLastIdentity] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma unmatched_false_iff (y) : toFinsupp2 g D c false y ↔ hasActiveRole c y true ∧ ¬ HasMatchingWitness g D c y := .rfl
lemma permutationTags_active_iff (ν : Bool → J → Fin n → F) (y) : permutationTags g D e₄ e₅ c ν y none = 1 ↔ hasActiveRole c y true ∨ HasMatchingWitness g D c y :=
  indicator_eq_one_iff.trans (by rw [unmatched_true_iff]; tauto)

structure OppositeKeyPairing (c : J × (Bool ⊕ CodeBit) → F) (μ : J → J) : Prop where
  partner2 : ∀ y, c (y, .inl true) = 1 → sameActiveKey (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, sameActiveKey (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma exists_opposite_key_pairing (h : hasOppositePairs fun j k => c (j, k)) : ∃ μ, OppositeKeyPairing c μ := by
  choose! μ m1 rho_inv_mul_rho hBound2_2 using h
  exact ⟨μ, m1, rho_inv_mul_rho, hBound2_2⟩

namespace OppositeKeyPairing
variable {μ : J → J} (h : OppositeKeyPairing c μ)
include h
lemma partner_has_opposite_role {y b} (a : hasActiveRole c y b) : hasActiveRole c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.partner2 y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma keys_eq_iff_partner {y b} (z) (a : hasActiveRole c y b) (a' : hasActiveRole c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.partner2 y a.1).2.2⟩
lemma inv2 {y b} (a : hasActiveRole c y b) : μ (μ y) = y :=
  ((h.keys_eq_iff_partner _ (h.partner_has_opposite_role a) (by simpa)).1 fun j => ((h.keys_eq_iff_partner _ a (h.partner_has_opposite_role a)).2 rfl j).symm).symm
lemma card_le_pow_two_of_fixed_squares (b) : #{y | hasActiveRole c y b} ≤ #{y | hasActiveRole c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.partner_has_opposite_role (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.inv2 (y := y) (b := b) (by simpa using a), e, h.inv2 (b := b) (by simpa using a')]
lemma unmatched_card_eq : #{y | toFinsupp2 g D c true y} = #{y | toFinsupp2 g D c false y} := by
  have a : #{y | HasMatchingWitness g D c y} = #{y | hasActiveRole c y false} := card_bij (fun y _ => selectedSource g D c y)
    (by simpa using fun y => selectedSource_has_false_role) (by simpa using fun y h z => selectedSource_injective_on_selected h) (by simpa using fun y => exists_selected_of_false_role)
  have b := card_filter_add_card_filter_not (s := {y | HasMatchingWitness g D c y}) (hasActiveRole c · true)
  have b' := card_filter_add_card_filter_not (s := {y | hasActiveRole c y true}) (HasMatchingWitness g D c)
  have := h.card_le_pow_two_of_fixed_squares true; have := h.card_le_pow_two_of_fixed_squares false
  simp only [filter_filter, unmatched_true_iff, unmatched_false_iff, and_comm (a := HasMatchingWitness g D c _) (b := hasActiveRole c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma unmatched_card_bound_of_mixing {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | toFinsupp2 g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.unmatched_card_eq ▸ H)
  have a : selectedAt .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [selectedAt, permutationWithLastIdentity, Fin.val_last, ite_true] at a
  refine (survives_of_le _ _ hi a.2.1).2.1 ⟨a.1, b.1, survives_of_le _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := exists_selection_of_not_surviving le_rfl f
  exact f.elim (fun f => false_role_excludes_true f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma twice_tag_weight_le (ν : Bool → J → Fin n → F) :
    2 * wt (permutationTags g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | toFinsupp2 g D c true y} := by
  have a : wt (permutationTags g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((indicator_eq_one_iff.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | hasActiveRole c y true} {y | toFinsupp2 g D c true y})
  have b : #{y | hasActiveRole c y true} + #{y | hasActiveRole c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => false_role_excludes_true b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.card_le_pow_two_of_fixed_squares true
  simp only [Bool.not_true] at this
  omega

def permutationEdge (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ CodeBit) → F) (μ : J → J) (y z : J) : Prop :=
  HasMatchingWitness g D c y ∧ z = μ (selectedSource g D c y) ∨ ¬ HasMatchingWitness g D c y ∧ ¬ hasActiveRole c z true ∧ growthRate (toFinsupp2 g D c false) y = growthRate (toFinsupp2 g D c true) z
lemma tags_eq_iff_permutationEdge (hk : card J < 2 ^ n) {y z} (a : hasActiveRole c y true ∨ HasMatchingWitness g D c y) (b : hasActiveRole c z true ∨ HasMatchingWitness g D c z) :
    (∀ i, permutationTags g D e₄ e₅ c (unmatchedRankBits g D c n) y (some (false, i)) = permutationTags g D e₄ e₅ c (unmatchedRankBits g D c n) z (some (true, i))) ↔
      permutationEdge g D c μ y z := by
  have v : ∀ S j, binaryEncode (binaryDecode n (growthRate S j)) = growthRate (J := J) S j := fun S j => binaryEncode_binaryDecode ((card_le_univ _).trans_lt hk)
  simp only [permutationEdge, permutationTags, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, routedValue_false, routedValue_true,
    unmatched_true_iff, unmatched_false_iff]
  have := fun k : HasMatchingWitness g D c y => h.partner_has_opposite_role (selectedSource_has_false_role k)
  have := fun k : HasMatchingWitness g D c y => h.keys_eq_iff_partner z (selectedSource_has_false_role k)
  by_cases p : HasMatchingWitness g D c y <;> by_cases p' : hasActiveRole c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, extendedKey, extend_zero_eq_iff, unmatchedRankBits, ← funext_iff (β := fun _ : Fin n => F), ← binaryEncode_injective.eq_iff, v] <;> grind

theorem exists_encoded_permutation_iff_consistent (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, EncodesPermutation (permutationTags g D e₄ e₅ c (unmatchedRankBits g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, sameActiveKey (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, routedValue g D c v false y = routedValue g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : hasActiveRole c y true ∨ HasMatchingWitness g D c y) =>
    show ∃ z, (hasActiveRole c z true ∨ HasMatchingWitness g D c z) ∧ permutationEdge g D c μ y z from by
      by_cases p : HasMatchingWitness g D c y
      · exact ⟨_, .inl (h.partner_has_opposite_role (selectedSource_has_false_role p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := exists_rank_eq (S := toFinsupp2 g D c true)
          ((rank_lt_card ((unmatched_false_iff y).2 ⟨by tauto, p⟩)).trans_eq h.unmatched_card_eq.symm)
        exact ⟨z, .inr ((unmatched_true_iff z).1 b).1, .inr ⟨p, ((unmatched_true_iff z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : HasMatchingWitness g D c y) => h.partner_has_opposite_role (selectedSource_has_false_role k)
  have hSpecOfMem := fun y (k : HasMatchingWitness g D c y) => h.inv2 (selectedSource_has_false_role k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if hasActiveRole c y true ∨ HasMatchingWitness g D c y then π y else y :=
    ⟨.ofBijective (fun y => if hasActiveRole c y true ∨ HasMatchingWitness g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := selectedSource_injective_on_selected (g := g) (D := D) (c := c) (y := y) (z := z)
        have := unmatched_false_iff (g := g) (D := D) (c := c) y; have := unmatched_false_iff (g := g) (D := D) (c := c) z
        have := hSpecOfMem y; have := hSpecOfMem z; have := rank_injective (S := toFinsupp2 g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold permutationEdge at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (permutationTags_active_iff e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [permutationTags_active_iff] at a b
    have := p1 y a; have := p2 y a; have := rank_injective (S := toFinsupp2 g D c true) (i := z) (j := π y)
    have := unmatched_true_iff (g := g) (D := D) (c := c) z; have := unmatched_true_iff (g := g) (D := D) (c := c) (π y)
    rw [h.tags_eq_iff_permutationEdge e₄ e₅ hk a b, hπ, if_pos a]; unfold permutationEdge at *; grind
  simp only [routedValue_false, routedValue_true, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : HasMatchingWitness g D c y => H _ _ (h.partner2 _ (selectedSource_has_false_role k).1)
    unfold permutationEdge at *; grind
  have k : ∀ y, hasActiveRole c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := exists_selected_of_false_role (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold permutationEdge at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.partner_has_opposite_role (b := true) ⟨t.1, by simp [b]⟩), h.inv2 (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end OppositeKeyPairing

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
