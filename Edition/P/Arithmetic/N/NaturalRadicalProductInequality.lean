/- Reading edition
Proves positivity and submultiplicativity of the product of distinct prime factors and
extends the inequality to arbitrary finite products by induction.
-/

module
public import P.Arithmetic.C.ConsecutivePowerfulPartProductBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData

namespace NaturalRadicalProductBound

theorem natural_radical_pos6 (m : ℕ) : 0 < abcRadical m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem natural_radical_mul_le8 (a b : ℕ) : abcRadical (a * b) ≤ abcRadical a * abcRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Nat.le_mul_of_pos_right (abcRadical 0) (natural_radical_pos6 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.le_mul_of_pos_left (abcRadical 0) (natural_radical_pos6 a)
  unfold abcRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
    Nat.pos_of_mem_primeFactors (Finset.mem_inter.mp hp).1)

end NaturalRadicalProductBound

theorem radical_prod_le_prod_radical : NaturalRadicalProductBound := by
  intro s f
  induction s using Finset.induction_on with
  | empty => simp [abcRadical]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (NaturalRadicalProductBound.natural_radical_mul_le8 _ _).trans (Nat.mul_le_mul_left _ ih)

end ArithmeticCore.ExplicitTowerInstances
