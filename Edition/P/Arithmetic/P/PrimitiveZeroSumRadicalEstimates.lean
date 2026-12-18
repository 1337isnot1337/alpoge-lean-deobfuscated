/- Reading edition
Specializes uniform zero-sum estimates to primitive integer tuples and combines the
three-term and four-term bounds using a common fourth power of the radical.
-/

module
public import P.Arithmetic.R.RationalValueReductionStatements
public import P.Roth.R.RadicalExponentCorollary
public import P.Roth.P.PrimitiveTupleFinitePlaces
public import P.Roth.P.PrimitiveTwoTermRelation

@[expose] public section

namespace ArithmeticCore.Deduction2.RationalValues2
open ArithmeticCore.Roth2.Subspace2

theorem one_le_prod_prime_factors (m : ℕ) : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
  have h : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h' : (1 : ℝ) ≤ ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_prod] at h'

theorem primitive_zero_sum_entry_bound {A : ℕ → ℕ → ℕ → ℕ} (hA : UniformZeroSumRadicalBound A) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hsum : ∑ i, x i = 0)
    (hPartialSum4 : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0)
    (hg : Finset.univ.gcd x = 1) (i : Fin (n + 1)) :
    |(x i : ℝ)| ≤ Real.exp (A n 1 0) *
      (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ (n.choose 2 + 1) := by
  have h := radical_estimate_of_explicit_constant hA primitive_integer_height_radical_bounds primitive_pair_input
    n 0 hn x hsum hg hPartialSum4 i
  have hR : ((StatementData.abcRadical (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  exact h

theorem mul_pow_le_mul_fourth_pow {B C ρ : ℝ} {k : ℕ} (hB : B ≤ C) (hB0 : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hk : k ≤ 4) : B * ρ ^ k ≤ C * ρ ^ 4 :=
  mul_le_mul hB (pow_le_pow_right₀ hρ hk) (by positivity) (hB0.trans hB)

theorem primitive_radical_bound_of_uniform_zero_sum : UniformZeroSumToPrimitiveRadicalBound := by
  intro A hA r x hr hsum hPartialSum4 hg i
  have hρ := one_le_prod_prime_factors (∏ j, x j).natAbs
  have hExpA2Le : Real.exp (A 2 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 3 1 0) : (0 : ℝ) ≤ A 3 1 0)])
  have hExpA3Le : Real.exp (A 3 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 2 1 0) : (0 : ℝ) ≤ A 2 1 0)])
  rcases hr with rfl | rfl
  · exact (primitive_zero_sum_entry_bound hA 2 le_rfl x hsum hPartialSum4 hg i).trans
      (mul_pow_le_mul_fourth_pow hExpA2Le (Real.exp_pos _).le hρ (by decide))
  · exact (primitive_zero_sum_entry_bound hA 3 (by norm_num) x hsum hPartialSum4 hg i).trans
      (mul_pow_le_mul_fourth_pow hExpA3Le (Real.exp_pos _).le hρ (by decide))

end ArithmeticCore.Deduction2.RationalValues2
