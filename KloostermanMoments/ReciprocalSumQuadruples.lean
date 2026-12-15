module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting pairs with equal sums and equal reciprocal sums

For a nonzero common sum, equality of reciprocal sums forces equality of
products: the reciprocal sum is the sum divided by the product. This leaves
only a pair and its swap. If the common sum is zero, both pairs consist of
opposites and their leading entries can be chosen independently.
-/

namespace ReciprocalSumTeaching

-- Project 04 · P.M96949 · lines 11–30 · adapted
/-- Equal ordinary and reciprocal sums give three possible pair shapes. -/
private lemma classifyPairs {F : Type*} [Field F] {a b c d : F}
    (aNe : a ≠ 0) (bNe : b ≠ 0) (cNe : c ≠ 0) (dNe : d ≠ 0)
    (sameSum : a + b = c + d) (sameReciprocalSum : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹) :
    (c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨ (b = -a ∧ d = -c) := by
  by_cases sumZero : a + b = 0
  · have otherSumZero : c + d = 0 := sameSum.symm.trans sumZero
    exact Or.inr (Or.inr
      ⟨eq_neg_of_add_eq_zero_right sumZero, eq_neg_of_add_eq_zero_right otherSumZero⟩)
  have reciprocalSumAsFraction {u v : F} (uNe : u ≠ 0) (vNe : v ≠ 0) :
      u⁻¹ + v⁻¹ = (u + v) / (u * v) := by
    apply (eq_div_iff (mul_ne_zero uNe vNe)).2
    rw [add_mul, ← mul_assoc, inv_mul_cancel₀ uNe, one_mul]
    rw [mul_left_comm v⁻¹ u v, inv_mul_cancel₀ vNe, mul_one, add_comm]
  have equalFractions : (a + b) / (a * b) = (a + b) / (c * d) := calc
    (a + b) / (a * b) = a⁻¹ + b⁻¹ := (reciprocalSumAsFraction aNe bNe).symm
    _ = c⁻¹ + d⁻¹ := sameReciprocalSum
    _ = (c + d) / (c * d) := reciprocalSumAsFraction cNe dNe
    _ = (a + b) / (c * d) := by rw [sameSum]
  have sameProduct : a * b = c * d := by
    have crossProduct :=
      (div_eq_div_iff (mul_ne_zero aNe bNe) (mul_ne_zero cNe dNe)).1 equalFractions
    exact (mul_left_cancel₀ sumZero crossProduct).symm
  -- With the same sum and product the two pairs are roots of the same quadratic.
  have rootFactor : (c - a) * (c - b) = 0 := calc
    (c - a) * (c - b) = c ^ 2 - (a + b) * c + a * b := by ring
    _ = c ^ 2 - (c + d) * c + c * d := by rw [sameSum, sameProduct]
    _ = 0 := by ring
  rcases mul_eq_zero.mp rootFactor with leftRoot | rightRoot
  · have cEqA : c = a := sub_eq_zero.mp leftRoot
    rw [cEqA] at sameSum
    exact Or.inl ⟨cEqA, (add_left_cancel sameSum).symm⟩
  · have cEqB : c = b := sub_eq_zero.mp rightRoot
    rw [cEqB, add_comm a b] at sameSum
    exact Or.inr (Or.inl ⟨cEqB, (add_left_cancel sameSum).symm⟩)

-- Project 04 · P.M96949 · lines 32–36 · adapted
/-- Quadruples of units whose two pairs have equal sums and reciprocal sums. -/
def equalSumReciprocalSumQuadruples (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] :
    Finset (Rˣ × Rˣ × Rˣ × Rˣ) :=
  Finset.univ.filter fun x =>
    (x.1 : R) + x.2.1 = x.2.2.1 + x.2.2.2 ∧
      ((x.1⁻¹ : Rˣ) : R) + ↑x.2.1⁻¹ = ↑x.2.2.1⁻¹ + ↑x.2.2.2⁻¹

-- Project 04 · P.M96949 · lines 38–69 · adapted
/-- Each of the three cover families is parametrized by two units. -/
theorem cardEqualSumReciprocalSumLe (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (equalSumReciprocalSumQuadruples F).card ≤ 3 * (Fintype.card F - 1) ^ 2 := by
  classical
  let pairs : Finset (Fˣ × Fˣ) := Finset.univ
  let matching := pairs.image fun p => (p.1, p.2, p.1, p.2)
  let swapped := pairs.image fun p => (p.1, p.2, p.2, p.1)
  let opposite := pairs.image fun p => (p.1, -p.1, p.2, -p.2)
  have covered : equalSumReciprocalSumQuadruples F ⊆ matching ∪ swapped ∪ opposite := by
    rintro ⟨a, b, c, d⟩ inQuadruples
    simp only [equalSumReciprocalSumQuadruples, Finset.mem_filter, Finset.mem_univ, true_and,
      Units.val_inv_eq_inv_val] at inQuadruples
    rcases classifyPairs a.ne_zero b.ne_zero c.ne_zero d.ne_zero
        inQuadruples.1 inQuadruples.2 with ⟨cVal, dVal⟩ | ⟨cVal, dVal⟩ | ⟨bVal, dVal⟩
    · obtain rfl : c = a := Units.ext cVal
      obtain rfl : d = b := Units.ext dVal
      have inMatching : (c, d, c, d) ∈ matching :=
        Finset.mem_image.2 ⟨(c, d), Finset.mem_univ _, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ inMatching)
    · obtain rfl : c = b := Units.ext cVal
      obtain rfl : d = a := Units.ext dVal
      have inSwapped : (d, c, c, d) ∈ swapped :=
        Finset.mem_image.2 ⟨(d, c), Finset.mem_univ _, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ inSwapped)
    · obtain rfl : b = -a := Units.ext (by rw [Units.val_neg]; exact bVal)
      obtain rfl : d = -c := Units.ext (by rw [Units.val_neg]; exact dVal)
      have inOpposite : (a, -a, c, -c) ∈ opposite :=
        Finset.mem_image.2 ⟨(a, c), Finset.mem_univ _, rfl⟩
      exact Finset.mem_union_right _ inOpposite
  have matchingSize : matching.card ≤ pairs.card := Finset.card_image_le
  have swappedSize : swapped.card ≤ pairs.card := Finset.card_image_le
  have oppositeSize : opposite.card ≤ pairs.card := Finset.card_image_le
  have pairsSize : pairs.card = (Fintype.card F - 1) ^ 2 := by
    dsimp only [pairs]
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units, pow_two]
  calc
    (equalSumReciprocalSumQuadruples F).card ≤ (matching ∪ swapped ∪ opposite).card :=
      Finset.card_le_card covered
    _ ≤ matching.card + swapped.card + opposite.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ pairs.card + pairs.card + pairs.card :=
      Nat.add_le_add (Nat.add_le_add matchingSize swappedSize) oppositeSize
    _ = 3 * (Fintype.card F - 1) ^ 2 := by rw [pairsSize]; ring

end ReciprocalSumTeaching
