/- Reading edition
Defines reduction to the residue field, proves arithmetic compatibility on integral
elements, characterizes equal reductions and lifts nonzero residues to valuation units.
-/

module
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace ReductionPolynomialActionStatement

variable {E : Type} [Field E] (O : ValuationSubring E)

open Classical in
def reduce (a : E) : IsLocalRing.ResidueField O :=
  if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

theorem reduce_of_mem {a : E} (h : a ∈ O) : reduce O a = IsLocalRing.residue O ⟨a, h⟩ := by
  unfold reduce
  rw [dif_pos h]

theorem reduce_coe3 (a : O) : reduce O a = IsLocalRing.residue O a := reduce_of_mem O a.2

theorem reduce_add3 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a + b) = reduce O a + reduce O b := by
  rw [reduce_of_mem O (add_mem ha hb), reduce_of_mem O ha, reduce_of_mem O hb, ← map_add]
  rfl

theorem reduce_sub2 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a - b) = reduce O a - reduce O b := by
  rw [reduce_of_mem O (sub_mem ha hb), reduce_of_mem O ha, reduce_of_mem O hb, ← map_sub]
  rfl

theorem reduce_mul2 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a * b) = reduce O a * reduce O b := by
  rw [reduce_of_mem O (mul_mem ha hb), reduce_of_mem O ha, reduce_of_mem O hb, ← map_mul]
  rfl

theorem reduce_pow {a : E} (ha : a ∈ O) (n : ℕ) : reduce O (a ^ n) = reduce O a ^ n := by
  rw [reduce_of_mem O (pow_mem ha n), reduce_of_mem O ha, ← map_pow]
  rfl

theorem reduce_eq_zero_iff3 {a : E} (ha : a ∈ O) : reduce O a = 0 ↔ O.valuation a < 1 := by
  rw [reduce_of_mem O ha, IsLocalRing.residue_eq_zero_iff]
  exact ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩

theorem reduce_eq_iff_sub_valuation_lt_one {a b : E} (ha : a ∈ O) (hb : b ∈ O) :
    reduce O a = reduce O b ↔ O.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← reduce_sub2 O ha hb, reduce_eq_zero_iff3 O (sub_mem ha hb)]

theorem exists_unit_reduce_eq {c : IsLocalRing.ResidueField O} (hc : c ≠ 0) :
    ∃ u : E, O.valuation u = 1 ∧ reduce O u = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, (ValuationSubring.valuation_eq_one_iff O a).1 ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 hc),
    reduce_coe3 O a⟩

end ReductionPolynomialActionStatement
end ArithmeticResults.LogCotangent2
