/- Reading edition
P.M66416 · Four properties of the radical, and what happens at zero

Here rad m is the product of the distinct primes dividing m. The set of prime factors of 0
is empty in Mathlib, so rad 0 = 1, the empty product. This value explains the hypotheses in
parts 3 and 4 of NaturalRadicalProperties.

1. rad(mn) ≤ rad m · rad n for all m, n (source lines 13–21). For nonzero m and n the primes
   of mn are the union of the two sets of primes. Multiplying over the union and then over
   the intersection gives rad m · rad n (line 19), and the product over the intersection is
   at least 1 (lines 20–21). For m = 6 and n = 10 this is 30 · 2 = 6 · 10. If m or n is 0,
   the left side is 1 (lines 14–17).
2. rad(mᵏ) = rad m for k > 0 (line 31). At k = 0 the power is 1, whose radical is 1.
3. rad m ≤ m for m > 0, since rad m divides m (lines 23–24). At m = 0 it would say 1 ≤ 0.
4. rad m ≤ rad n if m divides n and n ≠ 0 (lines 26–28): the primes of m are among those of
   n. The condition on n is needed, as 6 divides 0 and rad 0 = 1.

The proofs that start from abc take these four facts as one hypothesis. P.M75014 supplies
this theorem for it.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma natural_radical_pos2 (m : ℕ) : 0 < abcRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma natural_radical_mul_le4 (m n : ℕ) : abcRadical (m * n) ≤ abcRadical m * abcRadical n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [abcRadical] using Nat.one_le_iff_ne_zero.2 (natural_radical_pos2 n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [abcRadical] using Nat.one_le_iff_ne_zero.2 (natural_radical_pos2 m).ne'
  classical
  rw [abcRadical, Nat.primeFactors_mul hm hn, abcRadical, abcRadical, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma natural_radical_le_self3 (m : ℕ) (hm : 0 < m) : abcRadical m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma natural_radical_le_of_dvd (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : abcRadical m ≤ abcRadical n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem naturalRadical_properties : NaturalRadicalProperties :=
  ⟨natural_radical_mul_le4, fun m _ hk => by rw [abcRadical, Nat.primeFactors_pow m hk.ne', abcRadical], natural_radical_le_self3,
    natural_radical_le_of_dvd⟩

end ArithmeticResults
