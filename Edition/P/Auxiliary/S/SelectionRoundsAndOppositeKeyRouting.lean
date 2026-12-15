/- Reading edition
Defines survival through rounds of permutations for role-typed elements, selects partners
eliminated in each round, and shows the routed tags yield a permutation whose transport
condition matches invariance under the key relation.
-/

module

public import P.Auxiliary.P.PermutationCertificateBoxConsistency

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
  unfold DependsOnAtMost at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ => hs k).trans (by simp)),
    fun x y e => funext fun k => h k x y fun i hi => e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def survives : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => survives r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ survives r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ survives r ((g r)⁻¹ j))
lemma survives_of_le {r r' j} (h : r ≤ r') : survives g ty r' j → survives g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma role_survival_dependency_bound {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, DependsOnAtMost 2 (ty · j)) (r j) :
    DependsOnAtMost (2 * 6 ^ r) fun x => (ty x j, survives g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).eq_zero_of_zsmul_eq_zero (DependsOnAtMost.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).eq_zero_of_zsmul_eq_zero ((ih (g r j)).eq_zero_of_zsmul_eq_zero (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def permutationWithLastIdentity (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def selectedAt (y : J) (r : Fin (D + 1)) : Prop := ty ((permutationWithLastIdentity g D r)⁻¹ y) false ∧ survives g ty r ((permutationWithLastIdentity g D r)⁻¹ y) ∧
    survives g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma selected_endpoints_do_not_survive {y r r'} (h : selectedAt g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ survives g ty r' y ∧ ¬ survives g ty r' ((permutationWithLastIdentity g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : permutationWithLastIdentity g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (survives_of_le g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (survives_of_le g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma selection_round_unique {y y' r r'} (h : selectedAt g ty D y r) (h' : selectedAt g ty D y' r')
    (e : y = y' ∨ (permutationWithLastIdentity g D r)⁻¹ y = (permutationWithLastIdentity g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := selected_endpoints_do_not_survive h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := selected_endpoints_do_not_survive h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma exists_selection_of_not_surviving {j r} (l : r ≤ D) (h : ¬ survives g ty r j) :
    ∃ s, ty j false ∧ selectedAt g ty D (permutationWithLastIdentity g D s j) s ∨ ty j true ∧ selectedAt g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : survives g ty r j
    · have hs : r < D + 1 := by omega
      have e : permutationWithLastIdentity g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold selectedAt; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold selectedAt; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def selectionMatrix {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {CodeBit : Type} [Fintype CodeBit] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : CodeBit ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ CodeBit) → F)

def hasActiveRole (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def weightedProductSum (y : J) : Prop := ∃ s, selectedAt g (hasActiveRole c) D y s
def selectedSource (y : J) : J := if h : weightedProductSum g D c y then (permutationWithLastIdentity g D h.choose)⁻¹ y else y
def toFinsupp2 (b : Bool) (y : J) : Prop := cond b (selectedAt g (hasActiveRole c) D y (.last D)) (hasActiveRole c y true ∧ ¬ ∃ s, selectedAt g
    (hasActiveRole c) D y s)
def extendedKey (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def routedValue (v : J → F) (b : Bool) (y : J) : F :=
  cond b (indicator2 (hasActiveRole c y true) * v y) (selectionMatrix (selectedAt g (hasActiveRole c) D y) fun s => v ((permutationWithLastIdentity g D s)⁻¹ y))
def permutationTags (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (indicator2 (hasActiveRole c y true ∨ toFinsupp2 g D c true y)) fun i => Fin.cases (motive := fun _ => F) (indicator2 (toFinsupp2 g
      D c i.1 y))
    (fun j => if toFinsupp2 g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else routedValue g D c (extendedKey e₄ c · j)
        i.1 y) i.2
def unmatchedRankBits (n : ℕ) (b : Bool) (y : J) : Fin n → F := binaryDecode n (growthRate (toFinsupp2 g D c b) y)

variable {g D c}
lemma false_role_excludes_true {y} (a : hasActiveRole c y false) : ¬ hasActiveRole c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma selectedSource_has_false_role {y} (h : weightedProductSum g D c y) : hasActiveRole c (selectedSource g D c y) false := by
  unfold selectedSource; rw [dif_pos h]; exact h.choose_spec.1
private lemma selected_implies_selectedSource_eq {y s} (k : selectedAt g (hasActiveRole c) D y s) : weightedProductSum g D c y ∧ selectedSource g D c y = (permutationWithLastIdentity g D s)⁻¹ y := by
  have a : weightedProductSum g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold selectedSource; rw [dif_pos a, selection_round_unique a.choose_spec k (.inl rfl)]
lemma selectedSource_injective_on_selected {y z} (h : weightedProductSum g D c y) (h' : weightedProductSum g D c z) (e : selectedSource g D c y = selectedSource g D c z) : y = z := by
  rw [(selected_implies_selectedSource_eq h.choose_spec).2, (selected_implies_selectedSource_eq h'.choose_spec).2] at e
  have s := selection_round_unique h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma exists_selected_of_false_role {x} (h : hasActiveRole c x false) : ∃ y, weightedProductSum g D c y ∧ selectedSource g D c y = x := by
  by_cases k : survives g (hasActiveRole c) D x
  · have hx : selectedAt g (hasActiveRole c) D x (.last D) :=
      ⟨by simpa [permutationWithLastIdentity] using h, by simpa [permutationWithLastIdentity] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (selected_implies_selectedSource_eq hx).1, (selected_implies_selectedSource_eq hx).2.trans (by simp [permutationWithLastIdentity])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := exists_selection_of_not_surviving le_rfl k
    · exact ⟨_, (selected_implies_selectedSource_eq t).1, (selected_implies_selectedSource_eq t).2.trans (by simp)⟩
    · exact (false_role_excludes_true h t).elim
lemma routedValue_false (v : J → F) (y) : routedValue g D c v false y = if weightedProductSum g D c y then v (selectedSource g D c y) else 0 :=
    by
  by_cases k : ∃ s, selectedAt g (hasActiveRole c) D y s <;> simp [routedValue, selectionMatrix, selectedSource, weightedProductSum, k]
lemma routedValue_true (v : J → F) (y) : routedValue g D c v true y = if hasActiveRole c y true then v y else 0 := by
  by_cases k : hasActiveRole c y true <;> simp [routedValue, indicator2, k]
lemma unmatched_true_iff (y) : toFinsupp2 g D c true y ↔ weightedProductSum g D c y ∧ ¬ hasActiveRole c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, false_role_excludes_true (by simpa [permutationWithLastIdentity] using (k : selectedAt g (hasActiveRole c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma unmatched_false_iff (y) : toFinsupp2 g D c false y ↔ hasActiveRole c y true ∧ ¬ weightedProductSum g D c y := Iff.rfl
lemma permutationTags_active_iff (ν : Bool → J → Fin n → F) (y) : permutationTags g D e₄ e₅ c ν y none = 1 ↔ hasActiveRole c y true ∨ weightedProductSum g D c
    y := by
  rw [show permutationTags g D e₄ e₅ c ν y none = indicator2 (hasActiveRole c y true ∨ toFinsupp2 g D c true y) from rfl, indicator_eq_one_iff,
    unmatched_true_iff]
  tauto

structure OppositeKeyPairing (c : J × (Bool ⊕ CodeBit) → F) (μ : J → J) : Prop where
  partner2 : ∀ y, c (y, .inl true) = 1 → sameActiveKey (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, sameActiveKey (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma exists_opposite_key_pairing (h : hasOppositePairs fun j k => c (j, k)) : ∃ μ, OppositeKeyPairing c μ := by
  unfold hasOppositePairs at h
  choose! μ h using h
  exact ⟨μ, fun y k => (h y k).1, fun y k => (h y k).2.1, fun y k => (h y k).2.2⟩

namespace OppositeKeyPairing
variable {μ : J → J} (h : OppositeKeyPairing c μ)
include h
lemma partner_has_opposite_role {y b} (a : hasActiveRole c y b) : hasActiveRole c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.partner2 y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma keys_eq_iff_partner {y b} (z) (a : hasActiveRole c y b) (a' : hasActiveRole c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.partner2 y a.1).2.2⟩
lemma inv2 {y b} (a : hasActiveRole c y b) : μ (μ y) = y :=
    ((h.keys_eq_iff_partner y (h.partner_has_opposite_role a) (by simpa using a)).1 fun i => ((h.partner2 y a.1).2.2 i).symm).symm
lemma card_active_role_le_not (b) : #{y | hasActiveRole c y b} ≤ #{y | hasActiveRole c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.partner_has_opposite_role k)
  fun y k z k' e => by simp at k k'; rw [← h.inv2 k, e, h.inv2 k']
lemma unmatched_card_eq : #{y | toFinsupp2 g D c true y} = #{y | toFinsupp2 g D c false y} := by
  have e1 : #{y | weightedProductSum g D c y} = #{y | hasActiveRole c y false} :=
    card_bij (fun y _ => selectedSource g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact selectedSource_has_false_role k)
      (fun y k z k' e => selectedSource_injective_on_selected (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := exists_selected_of_false_role (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.card_active_role_le_not false
  have hTrueCase := h.card_active_role_le_not true
  have a1 := card_filter_add_card_filter_not (s := ({y | weightedProductSum g D c y} : Finset J)) (hasActiveRole c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | hasActiveRole c y true} : Finset J)) (weightedProductSum g D c)
  have a3 : #{y | hasActiveRole c y true ∧ weightedProductSum g D c y} = #{y | weightedProductSum g D c y ∧ hasActiveRole c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 hTrueCase
  simp only [unmatched_true_iff, unmatched_false_iff]
  omega
lemma unmatched_card_bound_of_mixing {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | toFinsupp2 g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | toFinsupp2 g D c false y} := by rwa [← h.unmatched_card_eq]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : selectedAt g (hasActiveRole c) D a (.last D) := ha
  have fa : survives g (hasActiveRole c) D a := ha'.2.2.1
  have ta : hasActiveRole c a false := by simpa [permutationWithLastIdentity] using ha'.1
  have fb : survives g (hasActiveRole c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := exists_selection_of_not_surviving hr.le n
    · exact false_role_excludes_true t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (survives_of_le g (hasActiveRole c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma twice_tag_weight_le (ν : Bool → J → Fin n → F) :
    2 * wt (permutationTags g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | toFinsupp2 g D c true y}
        := by
  have u : wt (permutationTags g D e₄ e₅ c ν · none) ≤ #{y | hasActiveRole c y true} + #{y | toFinsupp2 g D c true y} := by
    unfold wt; simp only [permutationTags_active_iff]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, unmatched_true_iff] at k ⊢; tauto
  have d : #{y | hasActiveRole c y true} + #{y | hasActiveRole c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => false_role_excludes_true b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.card_active_role_le_not true
  simp only [Bool.not_true] at this
  omega

def permutationEdge (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ CodeBit) → F) (μ : J → J) (y z : J) : Prop :=
  weightedProductSum g D c y ∧ z = μ (selectedSource g D c y) ∨ ¬ weightedProductSum g D c y ∧ ¬ hasActiveRole c z true ∧ growthRate (toFinsupp2 g D c false) y = growthRate (toFinsupp2
      g D c true) z
lemma tags_eq_iff_permutationEdge (hk : card J < 2 ^ n) {y z} (a : hasActiveRole c y true ∨ weightedProductSum g D c y) (b : hasActiveRole c z true ∨ weightedProductSum g D c
    z) :
    (∀ i, permutationTags g D e₄ e₅ c (unmatchedRankBits g D c n) y (some (false, i)) = permutationTags g D e₄ e₅ c (unmatchedRankBits g D c n) z (some
        (true, i))) ↔
      permutationEdge g D c μ y z := by
  have r2 : ∀ b' x, toFinsupp2 g D c b' x → growthRate (toFinsupp2 g D c b') x < 2 ^ n := fun b' x k =>
    (rank_lt_card k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [permutationTags, Option.elim, Fin.cases_zero, Fin.cases_succ, eq_indicator_iff_one_iff, indicator_eq_one_iff, routedValue_false,
      routedValue_true, extendedKey]
  by_cases hy : weightedProductSum g D c y <;> by_cases hz : hasActiveRole c z true
  · have n1 : ¬ toFinsupp2 g D c false y := fun k => k.2 hy
    have hNotSurvives : ¬ toFinsupp2 g D c true z := fun k => ((unmatched_true_iff z).1 k).2 hz
    simpa [n1, hNotSurvives, hy, hz, extend_zero_eq_iff, permutationEdge] using h.keys_eq_iff_partner z (selectedSource_has_false_role hy) hz
  · have n1 : ¬ toFinsupp2 g D c false y := fun k => k.2 hy
    have hz' : toFinsupp2 g D c true z := (unmatched_true_iff z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.partner_has_opposite_role (selectedSource_has_false_role hy)), k hy]
  · have hy1 : toFinsupp2 g D c false y := ⟨a.resolve_right hy, hy⟩
    have hNotSurvives : ¬ toFinsupp2 g D c true z := fun k => ((unmatched_true_iff z).1 k).2 hz
    refine iff_of_false (fun k => hNotSurvives (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : toFinsupp2 g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : toFinsupp2 g D c true z := (unmatched_true_iff z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, extend_zero_eq_iff, permutationEdge, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg binaryEncode (funext e : unmatchedRankBits g D c n false y = unmatchedRankBits g D c n true z)
      simpa only [unmatchedRankBits, binaryEncode_binaryDecode (r2 _ _ hy1), binaryEncode_binaryDecode (r2 _ _ hz')] using e'
    · intro e i; simp only [unmatchedRankBits, e]

theorem exists_encoded_permutation_iff_consistent (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, EncodesPermutation (permutationTags g D e₄ e₅ c (unmatchedRankBits g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, sameActiveKey (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, routedValue g D c v false y = routedValue g D c v true
        (π y) := by
  have tm : ∀ {x}, hasActiveRole c x false → hasActiveRole c (μ x) true := fun k => h.partner_has_opposite_role k
  have ex : ∀ y, ∃ z, ((hasActiveRole c y true ∨ weightedProductSum g D c y) →
      permutationEdge g D c μ y z ∧ (hasActiveRole c z true ∨ weightedProductSum g D c z)) ∧ (¬(hasActiveRole c y true ∨ weightedProductSum g D c y) → z = y) := by
    intro y
    by_cases a : hasActiveRole c y true ∨ weightedProductSum g D c y
    · by_cases hy : weightedProductSum g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (selectedSource_has_false_role hy))⟩, fun k => (k a).elim⟩
      have k : toFinsupp2 g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := exists_rank_eq ((rank_lt_card k).trans_eq h.unmatched_card_eq.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((unmatched_true_iff z).1 hz).2, e.symm⟩, .inr ((unmatched_true_iff z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa hEq26 using ex
  have hFEqOnSupport : ∀ {y}, weightedProductSum g D c y → f y = μ (selectedSource g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (hasActiveRole c z true ∨ weightedProductSum g D c z) → (hasActiveRole c z' true ∨ weightedProductSum g D c z') →
      permutationEdge g D c μ y z → permutationEdge g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, rank_injective ((unmatched_true_iff z).2 ⟨b.resolve_left hz, hz⟩)
      ((unmatched_true_iff z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have hFInjective : Function.Injective f := by
    intro y y' e
    by_cases a : hasActiveRole c y true ∨ weightedProductSum g D c y <;> by_cases a' : hasActiveRole c y' true ∨ weightedProductSum g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨hNotSurvives, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases hNotSurvives with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply selectedSource_injective_on_selected hy hy'
        rw [← h.inv2 (selectedSource_has_false_role hy), ← e1, e2, h.inv2 (selectedSource_has_false_role hy')]
      · exact (hz' (e1 ▸ tm (selectedSource_has_false_role hy))).elim
      · exact (hz (e2 ▸ tm (selectedSource_has_false_role hy'))).elim
      · exact rank_injective (⟨a.resolve_right hy, hy⟩ : toFinsupp2 g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : toFinsupp2 g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (hEq26 y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (hEq26 y a) ▸ (fa y' a').2)).elim
    · exact (hEq26 y a).symm.trans (e.trans (hEq26 y' a'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hFInjective),
    ⟨fun y k => hEq26 y (mt (permutationTags_active_iff e₄ e₅ _ y).2 k), fun y z a b => ?_⟩, fun v => ?_⟩
  · have a' := (permutationTags_active_iff e₄ e₅ _ y).1 a
    have b' := (permutationTags_active_iff e₄ e₅ _ z).1 b
    rw [h.tags_eq_iff_permutationEdge e₄ e₅ hk a' b']
    exact ⟨fun k => nu y z (f y) b' (fa y a').2 k (fa y a').1, fun e => by rw [e]; exact (fa y
        a').1⟩
  simp only [routedValue_false, routedValue_true, Equiv.ofBijective_apply]
  constructor
  · intro hWitness y
    by_cases hy : weightedProductSum g D c y
    · rw [if_pos hy, hFEqOnSupport hy, if_pos (tm (selectedSource_has_false_role hy))]; exact hWitness _ _ (h.partner2 _ (selectedSource_has_false_role hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : hasActiveRole c y true ∨ weightedProductSum g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [hEq26 y a]; exact fun k => a (.inl k)
  · intro hWitness
    have key : ∀ x, hasActiveRole c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := exists_selected_of_false_role (g := g) (D := D) k
      have := hWitness y
      rwa [if_pos hy, hFEqOnSupport hy, if_pos (tm (selectedSource_has_false_role hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : hasActiveRole c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.partner_has_opposite_role t), h.inv2 t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end OppositeKeyPairing

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
