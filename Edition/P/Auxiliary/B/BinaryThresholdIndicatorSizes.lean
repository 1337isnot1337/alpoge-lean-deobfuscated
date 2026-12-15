/- Reading edition
Bounds sizes of indicators comparing a binary encoding against thresholds and of capped
powers of two. Averages shifted floors over the cube of translations to represent the
powers 2^(off−S) translation-invariantly.
-/

module
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Encoder
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma auxiliary_space_binary_lt [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (c : ℕ) :
    hasSizeBound (5 * w + 1) fun x => indicator2 (binaryEncode (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact congr_fun2 (Carry2.binary_lt_with_carry w ha (fun i => DependsOnOneCoord.const (binaryDecode w c i)) (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 1))
      fun x => by simp [binaryEncode_binaryDecode hc]
  · exact congr_fun2 representable_one fun x => bool_indicator_of_true (by have := binaryEncode_lt_two_pow (a x); omega)

lemma auxiliary_space_le_binary [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (c : ℕ) :
    hasSizeBound (5 * w + 1) fun x => indicator2 (c ≤ binaryEncode (a x)) := by
  by_cases hc : c < 2 ^ w
  · exact congr_fun2 (Carry2.binary_lt_with_carry w ha (fun i => DependsOnOneCoord.const (binaryDecode w c i)) (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0))
      fun x => by simp [binaryEncode_binaryDecode hc]
  · exact of_size_le (congr_fun2 (atom_relation (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0) fun _ _ _ => False)
      fun x => bool_indicator_congr (iff_false_intro (by have := binaryEncode_lt_two_pow (a x); omega))) (by omega)

lemma auxiliary_space_binary_interval [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (h off H : ℕ) :
    hasSizeBound (10 * w + 2) fun x => indicator2 (off < h + binaryEncode (a x) ∧ h + binaryEncode (a x) ≤ H + off) :=
  of_size_le (congr_fun2 (indicator_and (auxiliary_space_le_binary ha (off + 1 - h)) (auxiliary_space_binary_lt ha (H + off + 1 - h)))
    fun x => bool_indicator_congr (by omega)) (by omega)

omit [Val] in
lemma sum_supported_bits_eq_pow_min (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (indicator2 (indicator2 (k.1 < m) = (0 : F) → z k = 0) : LaurentPoly) =
    2 ^ min n m := by
  refine (sum_prod_pi (X := fun _ => F)
    fun (k : Fin n) (y : F) => (indicator2 (indicator2 (k.1 < m) = (0 : F) → y = 0) : LaurentPoly)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (indicator2 (indicator2 (k.1 < m) = (0 : F) → y = 0) : LaurentPoly) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, indicator2, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma auxiliary_space_pow_min_binary [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, DependsOnOneCoord (a · i)) (n : ℕ) :
    hasSizeBound (1003 * (n + w + 1)) fun x => 2 ^ min n (binaryEncode (a x)) := by
  have h1 : hasSizeBound (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      indicator2 (∀ j, y (.inr (.inl j)) = indicator2 (j.1 < binaryEncode fun i => a (fun k => y (.inl k)) i)) :=
    unary_threshold_circuit (fun i => (ha i).reindex2 Sum.inl) fun j => DependsOnOneCoord.coord3 _
  have h2 : hasSizeBound (Fintype.card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      indicator2 (∀ k, y (.inr (.inl k)) = 0 → y (.inr (.inr k)) = 0) :=
    indicator_forall fun k => atom_relation (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.const 0) fun p q _ => p = 0 → q = 0
  refine of_size_le (congr_fun2 (sum_aux_vars (indicator_and h1 h2)) fun x => ?_) (by simp; omega)
  have e (o : Fin n → F) : (indicator2 (∀ j, o j = indicator2 (j.1 < binaryEncode (a x))) : LaurentPoly) =
      indicator2 (o = fun j => indicator2 (j.1 < binaryEncode (a x))) := bool_indicator_congr funext_iff.symm
  rw [sum_sum_type_fun, ← sum_supported_bits_eq_pow_min (binaryEncode (a x))]
  simp only [Sum.elim_inl, Sum.elim_inr, ← indicator_mul, ← mul_sum]
  eta_reduce
  simp only [e, sum_indicator_eq_mul_right, prod_boolIndicator]

omit [Val] in
lemma binary_encode_high_bits (z : Fin (T + w) → F) : binaryEncode (fun k => z (Fin.natAdd T k)) = binaryEncode z / 2 ^ T := by
  have hl := binaryEncode_lt_two_pow fun i : Fin T => z (Fin.castAdd w i)
  rw [binaryEncode_eq_sum] at hl
  rw [binaryEncode_eq_sum z, Fin.sum_univ_add, binaryEncode_eq_sum]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

private lemma size_bound_mul2 {s s' : ℕ} {Φ Ψ : (ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (h' : hasSizeBound s' Ψ) :
    hasSizeBound (s + s') fun x => Φ x * Ψ x :=
  hasSizeBound.mono (hasSizeBound.prod_sum_size (J := Bool) (s := fun t => if t then s else s')
    (Φ := fun t => if t then Φ else Ψ) fun t => by cases t <;> assumption) (by simp) fun x => by simp

lemma exists_shifted_quotient_power [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (hd : ∀ i, DependsOnOneCoord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → LaurentPoly, hasSizeBound (1100 * (n + T + w + 1)) f ∧
      ∀ x, binaryEncode (a x) ≤ off → f x = 2 ^ min n ((off - binaryEncode (a x) + binaryEncode (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (true, i))
  let a' (y : ι ⊕ Bool × Fin (T + w) → F) := a fun j => y (.inl j)
  let adInl (y : ι ⊕ Bool × Fin (T + w) → F) := ad fun j => y (.inl j)
  have hA := binary_add_circuit (T + w) (a := fun _ => binaryDecode (T + w) off) (b := fun y => tensorPow_regroup (T + w) (adInl y))
    (c := c) (fun _ => DependsOnOneCoord.const _) (dependsOnOneCoord_padTo fun i => (hd i).reindex2 Sum.inl) (fun _ => DependsOnOneCoord.coord3 _) (DependsOnOneCoord.const 0)
  have hB := binary_add_circuit (T + w) (a := q) (b := fun y => tensorPow_regroup (T + w) (a' y)) (c := c)
    (fun _ => DependsOnOneCoord.coord3 _) (dependsOnOneCoord_padTo fun i => (ha i).reindex2 Sum.inl) (fun _ => DependsOnOneCoord.coord3 _) (DependsOnOneCoord.const 0)
  have hP := auxiliary_space_pow_min_binary (a := fun y k => q y (Fin.natAdd T k)) (fun _ => DependsOnOneCoord.coord3 _) n
  refine ⟨_, of_size_le (sum_aux_vars (size_bound_mul2 (indicator_and hA hB) hP)) (by simp; omega), fun x hx => ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + binaryEncode (ad x) < 2 ^ (T + w) := by have := binaryEncode_lt_two_pow (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p => binaryDecode (T + w) (if p.1 then off + binaryEncode (ad x) - binaryEncode (a x) else off + binaryEncode (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (binaryEncode (fun i => b (false, i)) = off + binaryEncode (ad x) ∧
      binaryEncode (fun i => b (false, i)) = binaryEncode (fun i => b (true, i)) + binaryEncode (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ⟨congrFun (eq_binaryDecode_of_encode_eq h1), congrFun (eq_binaryDecode_of_encode_eq (by omega))⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [funext h1, funext h2, binaryEncode_binaryDecode hX, binaryEncode_binaryDecode (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := hoff.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  simp only [Sum.elim_inl, Sum.elim_inr, c, q, a', adInl, binaryEncode_padTo (Nat.le_add_left _ _),
    binaryEncode_padTo (Nat.le_add_right _ _), binaryEncode_binaryDecode ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, sum_indicator_eq_mul_right, b₀, ↓reduceIte]
  rw [binary_encode_high_bits, binaryEncode_binaryDecode (by omega)]
  congr 3
  omega

omit [Val] in
lemma sum_shifted_div_eq {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  exact_mod_cast Int.sum_range_add_ediv (q : ℤ) hN

omit [Val] in
lemma sum_capped_binary_div_eq {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : BinaryVector T, min n ((q + binaryEncode g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : BinaryVector T) : min n ((q + binaryEncode g) / 2 ^ T) = (q + binaryEncode g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := binaryEncode_lt_two_pow g; nlinarith)))
  simp_rw [this]
  conv_rhs => rw [← sum_shifted_div_eq h2 q, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ => rfl

lemma exists_invariant_difference_power [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (hd : ∀ i, DependsOnOneCoord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (BinaryVector T → ι → F) → LaurentPoly, hasTranslationInvariantSize (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, binaryEncode (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, hfx⟩ := exists_shifted_quotient_power ha hd n hoff
  refine ⟨_, translated_representation_laws.loc (T := T) hf, fun x S hx hS hSo hCond => ?_⟩
  simp only [fun g => hfx (x g) ((hS g).trans_le hSo), hS, hx, prod_pow_eq_pow_sum]
  rw [sum_capped_binary_div_eq (by omega)]

end
end AuxiliaryTheory.SignedSumProduct.Encoder
