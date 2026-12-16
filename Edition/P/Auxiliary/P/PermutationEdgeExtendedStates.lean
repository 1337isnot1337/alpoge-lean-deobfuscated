/- Reading edition
Extends local state and operator maps with edge-slot equality factors along permutation
endpoints. Proves unique slot occupancy, load counts at most twice the total
multiplicities, and a sum identity that merges shared values.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace Coloring2
variable {D X Λ C ExtraInput W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ)
  (m : D → X → ℕ)
  (st : X → Λ → Option (Option ExtraInput)) (op : X → C → (Λ → W) → LaurentPoly)

def inverseEndpoint (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma inverse_endpoint_endpoint (k : D) (b : Bool) (o : X) : inverseEndpoint π k b (normalize_permutation_endpoints π k b o) = o := by
  cases b <;> simp [inverseEndpoint, normalize_permutation_endpoints]
lemma endpoint_inverse_endpoint (k : D) (b : Bool) (v : X) : normalize_permutation_endpoints π k b (inverseEndpoint π k b v) = v := by
  cases b <;> simp [inverseEndpoint, normalize_permutation_endpoints]

def edgeSlotState (ExtraInput : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) :
    Option (Option (ExtraInput ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, inverseEndpoint π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def edgeEqualityFactor (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → LaurentPoly :=
  if i.2.2 < t then fun w => indicator2 (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def extendedSlotState (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (ExtraInput ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => edgeSlotState π ExtraInput v i (m i.1 (inverseEndpoint π i.1 i.2.1 v))
def extendedLocalFactor (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → LaurentPoly :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => edgeEqualityFactor cl W i (m i.1 (inverseEndpoint π i.1 i.2.1 v))

lemma lookup_tag_iff (v i) (t : D × X × Fin z) (b : Bool) : extendedSlotState π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (normalize_permutation_endpoints π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  obtain ⟨k', o, j'⟩ := t
  rcases i with i | ⟨k, c, j⟩ <;> simp [extendedSlotState, edgeSlotState]
  constructor
  · rintro ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp [endpoint_inverse_endpoint, h]
  · rintro ⟨h, rfl, rfl, rfl, rfl⟩
    simp [inverse_endpoint_endpoint, h]

lemma edge_absent_iff_inactive (t : D × X × Fin z) :
    (∀ b v i, extendedSlotState π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 := by
  simp only [ne_eq, lookup_tag_iff, not_and]
  exact ⟨fun h hp => h true _ _ hp rfl, fun h _ _ _ hp _ => h hp⟩

lemma edge_unique_endpoints_or_absent (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), extendedSlotState π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, extendedSlotState π m st v i ≠ some (some (.inr (t, b))) := by
  by_cases h : t.2.2 < m t.1 t.2.1 <;> simp [ExistsUnique, lookup_tag_iff, h]

lemma original_slot_unique {o : ExtraInput} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), extendedSlotState π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨⟨v, i⟩, hp, hu⟩ := h
  refine ⟨(v, .inl i), by simp [extendedSlotState, hp], ?_⟩
  rintro ⟨v', i' | i'⟩ h' <;> simp [extendedSlotState, edgeSlotState] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (v', i') h')
  rfl

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma active_endpoint_count_le :
    ∑ v, countSatisfying (fun i : D × Bool × Fin z => i.2.2 < m i.1 (inverseEndpoint π i.1 i.2.1 v)) ≤
      2 * ∑ k, ∑ o, m k o := by
  simp only [count_prod2]
  simp only [count_eq_card_filter, Fin.card_filter_val_lt]
  refine (sum_le_sum fun v _ => sum_le_sum fun k _ => sum_le_sum fun b _ =>
    Nat.min_le_right _ _).trans_eq ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fintype.sum_bool, Equiv.sum_comp (inverseEndpoint π k true) (m k),
    Equiv.sum_comp (inverseEndpoint π k false) (m k), two_mul]

private lemma card_sum_le_sum_add_twice_sum {A : Type} [Fintype A] {p : X × (A ⊕ D × Bool × Fin z) → Prop} {q : X → A → Prop}
    (h1 : ∀ v a, p (v, .inl a) → q v a)
    (h2 : ∀ v i, p (v, .inr i) → i.2.2 < m i.1 (inverseEndpoint π i.1 i.2.1 v)) :
    countSatisfying p ≤ ∑ v, countSatisfying (q v) + 2 * ∑ k, ∑ o, m k o :=
  (count_prod2 p).trans_le ((sum_le_sum fun v _ => (count_sum2 _).trans_le
    (add_le_add (count_mono2 (h1 v)) (count_mono2 (h2 v)))).trans
      (by rw [sum_add_distrib]; exact Nat.add_le_add_left (active_endpoint_count_le π m) _))

lemma extended_state_factor_count_le : countSatisfying (fun p : X × _ => extendedSlotState (z := z) π m st p.1 p.2 ≠ none) +
    countSatisfying (fun p : X × _ => extendedLocalFactor π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (countSatisfying (st v · ≠ none) + countSatisfying (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  refine le_trans (add_le_add (card_sum_le_sum_add_twice_sum π m (q := fun v => (st v · ≠ none)) ?_ ?_)
    (card_sum_le_sum_add_twice_sum π m (q := fun v => (op v · ≠ 1)) ?_ ?_)) (by rw [sum_add_distrib]; omega)
  all_goals (intro v a h; contrapose h; simp_all [extendedSlotState, extendedLocalFactor, edgeSlotState, edgeEqualityFactor, funext_iff])

lemma edge_slot_count_le :
    countSatisfying (fun p : X × _ => ∃ t, extendedSlotState (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans (card_sum_le_sum_add_twice_sum π m (q := fun _ (_ : Λ) => False) ?_ ?_) (by simp)
  all_goals (rintro v a ⟨t, h⟩; by_contra h'; simp_all [extendedSlotState, edgeSlotState])

variable [Fintype W] [Zero W]
lemma gradedPiece (x : ExtraInput → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, indicator2 (∀ i, IsSaturated2 (Sum.elim x fun t => y t.1) (extendedSlotState π m st v i) (w i)) *
      ∏ c, extendedLocalFactor π cl m op v c w =
      ∑ w, indicator2 (∀ i, IsSaturated2 x (st v i) (w i)) * (∏ c, op v c w) *
        indicator2 (∀ k b (j : Fin z), j < m k (inverseEndpoint π k b v) → w (cl k b j) = y (k, inverseEndpoint π k b v, j)) := by
  simp only [sum_sum_type_fun]
  refine sum_congr rfl fun u _ => ?_
  have hS : ∀ u', (∀ i, IsSaturated2 (Sum.elim x fun t => y t.1) (extendedSlotState π m st v i) (Sum.elim u u' i)) ↔
      (u' = fun n => if n.2.2 < m n.1 (inverseEndpoint π n.1 n.2.1 v) then y (n.1, inverseEndpoint π n.1 n.2.1 v, n.2.2)
        else 0) ∧ ∀ i, IsSaturated2 x (st v i) (u i) := by
    intro u'
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, extendedSlotState, funext_iff]
    rw [and_comm]
    refine and_congr (forall_congr' fun n => ?_) (forall_congr' fun i => ?_)
    · simp only [edgeSlotState]
      split_ifs <;> simp [IsSaturated2]
    · rcases st v i with _ | _ | o <;> simp [IsSaturated2]
  simp only [hS, ← indicator_mul, mul_assoc, sum_indicator_eq_mul_right, Fintype.prod_sum_type]
  simp only [extendedLocalFactor, Sum.elim_inl, Sum.elim_inr, edgeEqualityFactor, ite_apply, Pi.one_apply, ← prod_boolIndicator,
    Fintype.prod_prod_type]
  congr! with k b j
  split_ifs with h <;> simp [h]

lemma sum_shared_values_eq_edge_indicator (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (indicator2 ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (inverseEndpoint π k b v) → a v (cl k b j) = y (k, inverseEndpoint π k b v, j)) : LaurentPoly) =
      indicator2 (∀ k o (j : Fin z), j < m k o →
        a (normalize_permutation_endpoints π k false o) (cl k false j) = a (normalize_permutation_endpoints π k true o) (cl k true j)) := by
  refine sum_indicator_unique (fun y ⟨_, hy⟩ k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a (normalize_permutation_endpoints π t.1 false t.2.1) (cl t.1 false t.2.2) else 0,
      ⟨fun t ht => if_neg ht, fun v k b j hj => ?_⟩, fun y' ⟨h0, hy'⟩ => funext fun ⟨k, o, j⟩ => ?_⟩
  · rw [hy _ k false j, hy _ k true j, inverse_endpoint_endpoint, inverse_endpoint_endpoint] <;> rwa [inverse_endpoint_endpoint]
  · cases b <;> simp only [if_pos hj, endpoint_inverse_endpoint, h k _ j hj]
  · dsimp only
    split_ifs with hj
    · rw [hy' _ k false j, inverse_endpoint_endpoint]
      rwa [inverse_endpoint_endpoint]
    · exact h0 _ hj

lemma value2 (x : ExtraInput → W) :
    ∑ a : X → Λ → W, (∏ v, indicator2 (∀ i, IsSaturated2 x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      indicator2 (∀ k o (j : Fin z), j < m k o →
        a (normalize_permutation_endpoints π k false o) (cl k false j) = a (normalize_permutation_endpoints π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W,
      indicator2 (∀ t, (∀ b v i, extendedSlotState π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, indicator2 (∀ i, IsSaturated2 (Sum.elim x fun t => y t.1) (extendedSlotState π m st v i) (w i)) *
        ∏ c, extendedLocalFactor π cl m op v c w := by
  simp only [gradedPiece, edge_absent_iff_inactive, ← sum_prod_pi, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, prod_boolIndicator]
  rw [← sum_shared_values_eq_edge_indicator π cl m a, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← indicator_mul]
  ring

end Coloring2

lemma scaled_sum_le_of_sum_sq_le {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × X))) (f := fun p => (m p.1 p.2 : ℝ))
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul] at this
  have := le_of_sq_le_sq ((this.trans (by rw [mul_comm (card D : ℝ)]; gcongr)).trans h')
    (by positivity)
  rw [le_div_iff₀' (by positivity)] at this
  exact_mod_cast this

lemma CoordPolynomial.of_power_of_two_bounds {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : CoordPolynomial m S ν) (h1 : m ≤ 2 ^ e)
    (h2 : S ≤ 2 ^ e) :
    IsSmallEncodable e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b,
    of_size_le (V₀ := Val.empty2) c h2⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
