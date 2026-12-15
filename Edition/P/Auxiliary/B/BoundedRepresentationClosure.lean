/- Reading edition
Defines a bounded representation as a size-bounded sum-of-products form with variable
range and norm at most 2^(2s), and proves it is stable under monotonicity, composition,
multiplication, auxiliary summation and finite sums.
-/

module
public import P.Auxiliary.F.FamilySizeWithAdviceClosure

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → LaurentPoly}

omit [Val] in
lemma sum_unit_assignments (f : (Unit → F) → LaurentPoly) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma auxiliary_space_not_indicator {p : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) : hasSizeBound (10 * s + 11) fun x => indicator2 (¬ p x) := by
  have h1 : hasSizeBound (1 + s) fun y : ι ⊕ Unit → F => (-1 : LaurentPoly) * indicator2 (p fun i => y (Sum.inl i)) :=
    (hasSizeBound.val (DependsOnOneCoord.coord3 (Sum.inr ())) (DependsOnOneCoord.coord3 (Sum.inr ())) (DependsOnOneCoord.coord3 (Sum.inr ())) fun _ _ _ => -1).mul (reindex_vars h Sum.inl)
  refine hasSizeBound.mono (sum_aux_vars (B := Unit) (circuit_ite (DependsOnOneCoord.coord3 (Sum.inr ())) (representable_one (s := 0)) h1)) (by simp; omega) fun x => ?_
  rw [sum_unit_assignments]
  by_cases hp : p x <;> simp [indicator2, hp]

lemma sum_one_hot_products [Fintype J] (f : J → LaurentPoly) :
    ∑ e : J → F, indicator2 (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * indicator2 (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  refine (Fintype.sum_of_injective (fun j k => (indicator2 (k = j) : F)) (fun j j' e => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · simpa [indicator2] using congrFun e j
  · by_contra h0
    obtain ⟨h1, h2⟩ : (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) ∧ ¬ ∀ j, e j = 0 :=
      of_indicator_ne_zero (K := LaurentPoly) (by rw [bool_indicator_and]; exact left_ne_zero_of_mul h0)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    have hj1 : e j = 1 := (zmod2_eq_zero_or_one _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    by_cases hk : k = j
    · simp [indicator2, hk, hj1]
    · simp [indicator2, hk, h1 (j, k) (Ne.symm hk) hj1]
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [indicator2, hk]) (by simp)]
    simp [indicator2]

lemma auxiliary_space_finset_sum [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, hasSizeBound s (Φ j)) :
    hasSizeBound (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have hp : hasSizeBound (Fintype.card (J × J) * 1) fun y : ι ⊕ J → F =>
      indicator2 (∀ q : J × J, q.1 ≠ q.2 → y (Sum.inr q.1) = 1 → y (Sum.inr q.2) = 0) :=
    indicator_forall fun q => atom_relation (DependsOnOneCoord.coord3 (Sum.inr q.1)) (DependsOnOneCoord.coord3 (Sum.inr q.2)) (DependsOnOneCoord.coord3 (Sum.inr q.2))
      fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0
  have hz : hasSizeBound (10 * (Fintype.card J * 1) + 11) fun y : ι ⊕ J → F => indicator2 (¬ ∀ j, y (Sum.inr j) = 0) :=
    auxiliary_space_not_indicator (indicator_forall fun j => atom_relation (DependsOnOneCoord.coord3 (Sum.inr j)) (DependsOnOneCoord.coord3 (Sum.inr j)) (DependsOnOneCoord.coord3 (Sum.inr j)) fun a _ _ => a = 0)
  have hq : hasSizeBound (Fintype.card J * (10 * s)) fun y : ι ⊕ J → F =>
      ∏ j, if y (Sum.inr j) = 1 then Φ j (fun i => y (Sum.inl i)) else 1 :=
    prod_uniform fun j => conditional_rule _ _ _ _ (DependsOnOneCoord.coord3 (Sum.inr j)) (reindex_vars (h j) Sum.inl)
  refine hasSizeBound.mono (sum_aux_vars (B := J) ((hp.mul hz).mul hq)) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod]; ring
  · exact sum_one_hot_products (J := J) fun j => Φ j x

def BoundedRepresentation (D i s : ℕ) (Φ : (ι → F) → LaurentPoly) : Prop :=
  hasSizeBound s Φ ∧ ∀ y, VarsInRange i (i + 1) (Φ y) ∧ norm2 D (Φ y) ≤ 2 ^ (2 * s)

omit [Val] in
private lemma norm_sum_le_two_pow_add {κ : Type} [Fintype κ] {f : κ → LaurentPoly} {a c : ℕ} (h : ∀ k, norm2 D (f k) ≤ 2 ^ c)
    (ha : Fintype.card κ ≤ 2 ^ a) : norm2 D (∑ k, f k) ≤ 2 ^ (a + c) := by
  refine (norm_sum_le2 _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_)
  rw [nsmul_eq_mul, card_univ, pow_add]
  gcongr
  exact_mod_cast ha

namespace BoundedRepresentation
lemma mono (h : BoundedRepresentation D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : BoundedRepresentation D i s' Ψ := by
  refine ⟨hasSizeBound.mono h.1 hs e, fun y => ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
lemma of_indicator {p : (ι → F) → Prop} (h : hasSizeBound s fun x => indicator2 (p x)) : BoundedRepresentation D i s fun x => indicator2 (p x) := by
  refine ⟨h, fun y => ⟨?_, (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩⟩
  show VarsInRange i (i + 1) (indicator2 (p y))
  by_cases hp : p y
  · rw [bool_indicator_of_true hp]; simpa using VarsInRange.intCast2 (lo := i) (hi := i + 1) 1
  · rw [bool_indicator_of_false hp]; exact VarsInRange.topPath
lemma comp {κ : Type} (h : BoundedRepresentation D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, DependsOnOneCoord fun x => g x j) :
    BoundedRepresentation D i s fun x => Φ (g x) :=
  ⟨h.1.comp hg, fun x => h.2 (g x)⟩
lemma mul (h : BoundedRepresentation D i s Φ) (h' : BoundedRepresentation D i s' Ψ) : BoundedRepresentation D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  calc norm2 D (Φ y * Ψ y) ≤ norm2 D (Φ y) * norm2 D (Ψ y) := norm_mul_le2
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * s') := mul_le_mul (h.2 y).2 (h'.2 y).2 (normOf_nonneg _ _) (by positivity)
    _ = 2 ^ (2 * (s + s')) := by rw [mul_add, pow_add]
lemma sum2 [Fintype B] {Φ : (ι ⊕ B → F) → LaurentPoly} (h : BoundedRepresentation D i s Φ) :
    BoundedRepresentation D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  refine ⟨sum_aux_vars h.1, fun y => ⟨VarsInRange.sum2 fun b _ => (h.2 _).1, ?_⟩⟩
  refine (norm_sum_le_two_pow_add (a := Fintype.card B) (fun b => (h.2 _).2) (by simp)).trans
    (pow_le_pow_right₀ one_le_two (by omega))
lemma append2 [Fintype J] {Φ : J → (ι → F) → LaurentPoly} (h : ∀ j, BoundedRepresentation D i s (Φ j)) :
    BoundedRepresentation D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨auxiliary_space_finset_sum fun j => (h j).1, fun y => ⟨VarsInRange.sum2 fun j _ => ((h j).2 y).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card J) with hIndexJ | hIndexJ
  · have := Fintype.card_eq_zero_iff.mp hIndexJ
    simp
  refine (norm_sum_le_two_pow_add (a := Fintype.card J) (fun j => ((h j).2 y).2) Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end BoundedRepresentation

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
