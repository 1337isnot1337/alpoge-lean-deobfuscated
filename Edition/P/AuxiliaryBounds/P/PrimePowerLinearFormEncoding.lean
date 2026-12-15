/- Reading edition
Encodes two related linear forms using residues, a digit and bounded quotients, proves
decoding and injectivity on the valid range, and compares cardinalities.
-/

module
public import P.AuxiliaryBounds.T.ThreeDigitAffineCoordinates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {p n H N' : ℕ} {v : ℤ}

def liftResidueWithQuotient (p n : ℕ) (e : ZMod (p ^ (n + 1))) (R : ℕ) : ℤ :=
  ((e.val : ℕ) : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (R : ℤ)

def decodeDifference (p n : ℕ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  (liftResidueWithQuotient p n (e + (p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) R' - liftResidueWithQuotient p n e R) / p

def decodeIntercept (p n : ℕ) (v : ℤ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  liftResidueWithQuotient p n e R - v * decodeDifference p n e y R R'

def decodeLinearFormData (p n H N' : ℕ) (v : ℤ)
    (t : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :
    DigitTriple H N' :=
  tripleOfIntegers H N' (decodeIntercept p n v t.1 t.2.1 t.2.2.1 t.2.2.2 % H) (decodeIntercept p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H)
    (decodeIntercept p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H + decodeDifference p n t.1 t.2.1 t.2.2.1 t.2.2.2)

def encodeLinearFormData (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : DigitTriple H N') :
    ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
  ((linearCombo3 v x : ZMod (p ^ (n + 1))), (quotientDifference x : ZMod (p ^ n)),
    toFinClamped _ ((linearCombo3 v x).toNat / p ^ (n + 1)), toFinClamped _ ((linearCombo3 (v + p) x).toNat / p ^ (n + 1)))

def linearFormsInRange (p n H N' : ℕ) (v : ℤ) (x : DigitTriple H N') : Prop :=
  0 ≤ linearCombo3 v x ∧ linearCombo3 v x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ) ∧
    0 ≤ linearCombo3 (v + p) x ∧ linearCombo3 (v + p) x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ)

theorem linear_combo_add_p (x : DigitTriple H N') : linearCombo3 (v + p) x = linearCombo3 v x + p * quotientDifference x := by
  unfold linearCombo3
  ring

theorem linear_combo_add_p_mod_pow [NeZero p] (x : DigitTriple H N') :
    ((linearCombo3 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((quotientDifference x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1)))) = (linearCombo3 (v + p) x : ZMod (p ^ (n + 1))) := by
  rw [prime_mul_val_cast_eq rfl, linear_combo_add_p]
  push_cast
  ring

theorem decode_encode_of_in_range [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) {x : DigitTriple H N'}
    (hx : linearFormsInRange p n H N' v x) : decodeLinearFormData p n H N' v (encodeLinearFormData p n H N' v x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : liftResidueWithQuotient p n (linearCombo3 v x : ZMod (p ^ (n + 1)))
      (toFinClamped (H * N' / p ^ (n + 1)) ((linearCombo3 v x).toNat / p ^ (n + 1))).val = linearCombo3 v x :=
    val_add_mul_toFinClamped_eq h0 h1
  have e2 : liftResidueWithQuotient p n ((linearCombo3 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((quotientDifference x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1))))
      (toFinClamped (H * N' / p ^ (n + 1)) ((linearCombo3 (v + p) x).toNat / p ^ (n + 1))).val = linearCombo3 (v + p) x := by
    rw [linear_combo_add_p_mod_pow]
    exact val_add_mul_toFinClamped_eq h2 h3
  have hY : decodeDifference p n (linearCombo3 v x : ZMod (p ^ (n + 1))) (quotientDifference x : ZMod (p ^ n))
      (toFinClamped (H * N' / p ^ (n + 1)) ((linearCombo3 v x).toNat / p ^ (n + 1))).val
      (toFinClamped (H * N' / p ^ (n + 1)) ((linearCombo3 (v + p) x).toNat / p ^ (n + 1))).val = quotientDifference x := by
    unfold decodeDifference
    rw [e1, e2, linear_combo_add_p, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hp0]
  have hU : decodeIntercept p n v (linearCombo3 v x : ZMod (p ^ (n + 1))) (quotientDifference x : ZMod (p ^ n))
      (toFinClamped (H * N' / p ^ (n + 1)) ((linearCombo3 v x).toNat / p ^ (n + 1))).val
      (toFinClamped (H * N' / p ^ (n + 1)) ((linearCombo3 (v + p) x).toNat / p ^ (n + 1))).val = packedInteger x := by
    unfold decodeIntercept
    rw [hY, e1]
    unfold linearCombo3
    ring
  unfold decodeLinearFormData encodeLinearFormData
  dsimp only
  rw [hU, hY]
  exact triple_of_packed_difference_eq_self hH x

theorem join_digits_of_nonneg_int [NeZero p] {L : ℤ} (h0 : 0 ≤ L) :
    appendBasePDigit p n (L : ZMod (p ^ n)) ((L.toNat / p ^ n : ℕ) : ZMod p) = (L : ZMod (p ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simpa using joinDigits_natCast (p := p) (n := n) m

def encodeSplitDigits (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : DigitTriple H N') :
    (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :=
  (((linearCombo3 v x : ZMod (p ^ n)), (quotientDifference x : ZMod (p ^ n))), (((linearCombo3 v x).toNat / p ^ n : ℕ) : ZMod p),
    toFinClamped _ ((linearCombo3 v x).toNat / p ^ (n + 1)), toFinClamped _ ((linearCombo3 (v + p) x).toNat / p ^ (n + 1)))

theorem join_encoded_digits_eq_linear_combo [NeZero p] [NeZero (H * N' / p ^ (n + 1))] {x : DigitTriple H N'} (h0 : 0 ≤ linearCombo3 v x) :
    appendBasePDigit p n (encodeSplitDigits p n H N' v x).1.1 (encodeSplitDigits p n H N' v x).2.1 = (linearCombo3 v x : ZMod (p ^ (n + 1))) :=
  join_digits_of_nonneg_int h0

theorem encode_split_digits_inj_on_range [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) :
    Set.InjOn (encodeSplitDigits p n H N' v) {x | linearFormsInRange p n H N' v x} := by
  have key : ∀ x, linearFormsInRange p n H N' v x → decodeLinearFormData p n H N' v
      (appendBasePDigit p n (encodeSplitDigits p n H N' v x).1.1 (encodeSplitDigits p n H N' v x).2.1, (encodeSplitDigits p n H N' v x).1.2,
        (encodeSplitDigits p n H N' v x).2.2.1, (encodeSplitDigits p n H N' v x).2.2.2) = x := by
    intro x hx
    rw [join_encoded_digits_eq_linear_combo hx.1]
    exact decode_encode_of_in_range hH hx
  intro x hx y hy h
  rw [← key x hx, ← key y hy, h]

theorem digit_index_ne_of_level_ne {q q' l l' : ℕ} (h : l ≠ l') : digitIndex q l ≠ digitIndex q' l' := by
  intro e
  have e' := congrArg (fun m : CoordSlot => m.2) e
  simp only [digitIndex] at e'
  exact h e'

theorem card_digit_domain (hH : 2 ≤ H) (hN : 2 ≤ N') : Fintype.card (DigitTriple H N') = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (tripleIndices H N') (fun m => SizedIndex.size m)]
  rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨digit_index_ne_of_level_ne (by omega), digit_index_ne_of_level_ne (by omega)⟩),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton]
      exact digit_index_ne_of_level_ne (by omega)),
    Finset.prod_singleton, size_digit_index hH, size_digit_index hN, size_digit_index hN]

theorem card_split_encoding_le_domain [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) :
    Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) ×
      (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)))) ≤ Fintype.card (DigitTriple H N') := by
  rw [card_digit_domain hH hN]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hDivMulLe : H * N' / p ^ (n + 1) * p ^ (n + 1) ≤ H * N' := Nat.div_mul_le_self _ _
  have h1 : (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 ≤ (H * N') ^ 2 := Nat.pow_le_pow_left hDivMulLe 2
  have h2 : H * (H * (N' * N')) ≤ p * (H * (N' * N')) := Nat.mul_le_mul_right _ hHp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p * (p ^ n * p ^ n * (p * (H * N' / p ^ (n + 1) * (H * N' / p ^ (n + 1)))))
      = (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 := by ring
    _ ≤ (H * N') ^ 2 := h1
    _ = H * (H * (N' * N')) := by ring
    _ ≤ p * (H * (N' * N')) := h2

end ZeroEstimates
