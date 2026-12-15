/- Reading edition
Encodes three bounded digits by a mixed radix integer and a difference, defines their
affine combination, and proves that the two integers recover the original digits.
-/

module
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
public import P.ZeroEstimates.J.JoiningDigitsModuloPrimePowers

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

abbrev tripleIndices (H N' : ℕ) : Finset CoordSlot := {digitIndex H 0, digitIndex N' 1, digitIndex N' 2}

abbrev DigitTriple (H N' : ℕ) : Type := (m : tripleIndices H N') → Fin (SizedIndex.size (m : CoordSlot))

theorem size_digit_index {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : SizedIndex.size (digitIndex q l) = q := by
  show (digitIndex q l).1 + 2 = q
  simp only [digitIndex]
  omega

theorem pair_index_size_pos (m : CoordSlot) : 0 < SizedIndex.size m := by
  show 0 < m.1 + 2
  omega

variable {H N' : ℕ}

theorem remainder_index_mem : digitIndex H 0 ∈ tripleIndices H N' := Finset.mem_insert_self _ _

theorem first_quotient_index_mem : digitIndex N' 1 ∈ tripleIndices H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem second_quotient_index_mem : digitIndex N' 2 ∈ tripleIndices H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def remainderDigit (x : DigitTriple H N') : ℤ := ((x ⟨digitIndex H 0, remainder_index_mem⟩ : ℕ) : ℤ)

def firstQuotientDigit (x : DigitTriple H N') : ℤ := ((x ⟨digitIndex N' 1, first_quotient_index_mem⟩ : ℕ) : ℤ)

def secondQuotientDigit (x : DigitTriple H N') : ℤ := ((x ⟨digitIndex N' 2, second_quotient_index_mem⟩ : ℕ) : ℤ)

def packedInteger (x : DigitTriple H N') : ℤ := remainderDigit x + (H : ℤ) * firstQuotientDigit x

def quotientDifference (x : DigitTriple H N') : ℤ := secondQuotientDigit x - firstQuotientDigit x

def linearCombo3 (v : ℤ) (x : DigitTriple H N') : ℤ := packedInteger x + v * quotientDifference x

theorem remainder_digit_bounds (hH : 2 ≤ H) (x : DigitTriple H N') : 0 ≤ remainderDigit x ∧ remainderDigit x < H := by
  have h : ((x ⟨digitIndex H 0, remainder_index_mem⟩ : ℕ)) < H := lt_of_lt_of_eq (x ⟨digitIndex H 0, remainder_index_mem⟩).isLt (size_digit_index hH 0)
  unfold remainderDigit
  omega

theorem first_quotient_digit_bounds (hN : 2 ≤ N') (x : DigitTriple H N') : 0 ≤ firstQuotientDigit x ∧ firstQuotientDigit x < N' := by
  have h : ((x ⟨digitIndex N' 1, first_quotient_index_mem⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨digitIndex N' 1, first_quotient_index_mem⟩).isLt (size_digit_index hN 1)
  unfold firstQuotientDigit
  omega

theorem second_quotient_digit_bounds (hN : 2 ≤ N') (x : DigitTriple H N') : 0 ≤ secondQuotientDigit x ∧ secondQuotientDigit x < N' := by
  have h : ((x ⟨digitIndex N' 2, second_quotient_index_mem⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨digitIndex N' 2, second_quotient_index_mem⟩).isLt (size_digit_index hN 2)
  unfold secondQuotientDigit
  omega

theorem integer_lift_coord_eq_digit {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : SampleDomain) : lift2 (coord2 q l) o = ((o (digitIndex q l) : ℕ) : ℤ) := by
  unfold lift2 coord2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (o (digitIndex q l)).isLt (size_digit_index hq l))]

theorem packed_integer_eq_of_restrict (hH : 2 ≤ H) (hN : 2 ≤ N') (o : SampleDomain) : packedDigitValue H N' o = packedInteger (restrictTo (tripleIndices H N') o) := by
  unfold packedDigitValue packedInteger remainderDigit firstQuotientDigit
  rw [integer_lift_coord_eq_digit hH, integer_lift_coord_eq_digit hN]
  rfl

theorem quotient_difference_eq_of_restrict (hN : 2 ≤ N') (o : SampleDomain) : digitDifference N' o = quotientDifference (restrictTo (tripleIndices H N') o) := by
  unfold digitDifference quotientDifference firstQuotientDigit secondQuotientDigit
  rw [integer_lift_coord_eq_digit hN, integer_lift_coord_eq_digit hN]
  rfl

def tripleOfIntegers (H N' : ℕ) (r a a' : ℤ) : DigitTriple H N' := fun m =>
  ⟨((if (m : CoordSlot) = digitIndex H 0 then r else if (m : CoordSlot) = digitIndex N' 1 then a else a') %
      (SizedIndex.size (m : CoordSlot) : ℤ)).toNat, by
    have h1 := pair_index_size_pos (m : CoordSlot)
    have h2 := Int.emod_nonneg (if (m : CoordSlot) = digitIndex H 0 then r else if (m : CoordSlot) = digitIndex N' 1 then a else a')
      (show (SizedIndex.size (m : CoordSlot) : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (if (m : CoordSlot) = digitIndex H 0 then r else if (m : CoordSlot) = digitIndex N' 1 then a else a')
      (show (0 : ℤ) < SizedIndex.size (m : CoordSlot) by omega)
    omega⟩

theorem toNat_emod_natCast_of_lt {k s : ℕ} (h : k < s) : (((k : ℤ) % (s : ℤ)).toNat) = k := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast k

theorem triple_of_digits_eq_self (x : DigitTriple H N') : tripleOfIntegers H N' (remainderDigit x) (firstQuotientDigit x) (secondQuotientDigit x) = x := by
  have hDigitOneNeHZero : digitIndex N' 1 ≠ digitIndex H 0 := by
    intro h
    have h' := congrArg (fun n : CoordSlot => n.2) h
    simp only [digitIndex] at h'
    omega
  have hDigitTwoNeHZero : digitIndex N' 2 ≠ digitIndex H 0 := by
    intro h
    have h' := congrArg (fun n : CoordSlot => n.2) h
    simp only [digitIndex] at h'
    omega
  have h21 : digitIndex N' 2 ≠ digitIndex N' 1 := by
    intro h
    have h' := congrArg (fun n : CoordSlot => n.2) h
    simp only [digitIndex] at h'
    omega
  funext m
  obtain ⟨m, hm⟩ := m
  apply Fin.ext
  have hm' := hm
  simp only [tripleIndices, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hlt := (x ⟨m, hm⟩).isLt
  rcases hm' with rfl | rfl | rfl
  · dsimp only [tripleOfIntegers]
    rw [if_pos rfl]
    exact toNat_emod_natCast_of_lt hlt
  · dsimp only [tripleOfIntegers]
    rw [if_neg hDigitOneNeHZero, if_pos rfl]
    exact toNat_emod_natCast_of_lt hlt
  · dsimp only [tripleOfIntegers]
    rw [if_neg hDigitTwoNeHZero, if_neg h21]
    exact toNat_emod_natCast_of_lt hlt

theorem triple_of_packed_difference_eq_self (hH : 2 ≤ H) (x : DigitTriple H N') :
    tripleOfIntegers H N' (packedInteger x % H) (packedInteger x / H) (packedInteger x / H + quotientDifference x) = x := by
  obtain ⟨h0, h1⟩ := remainder_digit_bounds hH x
  have hHNeZero : (H : ℤ) ≠ 0 := by omega
  have hr : packedInteger x % H = remainderDigit x := by
    unfold packedInteger
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have ha : packedInteger x / H = firstQuotientDigit x := by
    unfold packedInteger
    rw [Int.add_mul_ediv_left _ _ hHNeZero, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [hr, ha, show firstQuotientDigit x + quotientDifference x = secondQuotientDigit x by unfold quotientDifference; ring]
  exact triple_of_digits_eq_self x

end ZeroEstimates
