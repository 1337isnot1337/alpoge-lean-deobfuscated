import Statements.AbcInequalityRationals
import P.Auxiliary.A.AbcConjectureStatement

/-!
# From the published exponents to every positive ε

The published inequality gives one exponent for each natural number n.
Given ε > 0, choose n before looking at a, b or c. This makes the same
tower bound work for every triple. The only comparison left is between
two powers of a radical, whose base is at least one.

This file imports the two statements. The companion check supplies the proof.
-/

open AbcInequalityRationals.AbcStatement UniqueFactorizationMonoid

namespace RationalAbcReading

theorem ordinary_of_explicit (h : AbcInequalityRationals.Statement) :
    AuxiliaryTheory.AbcWithArbitraryConstant := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨(tower 3 (12 * n + 90) : ℕ), ?_⟩
  intro a b c ha hb hab coprime
  have bound := h n a b c ha hb coprime hab
  -- Both radicals take a product over the distinct prime divisors.
  unfold naturalRadical at bound
  rw [← Nat.radical_eq_prod_primeFactors] at bound
  have one_le : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by
    exact_mod_cast Nat.radical_pos _
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one_le (add_le_add_right hn.le 1))
    (Nat.cast_nonneg _))

end RationalAbcReading
