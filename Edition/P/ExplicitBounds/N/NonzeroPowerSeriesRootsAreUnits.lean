/- Reading edition
Compares orders of polynomial terms to show that every nonzero power series root of a
monic polynomial whose nonzero coefficients are units has nonzero constant coefficient.
-/

import P.ExplicitBounds.P.PowerSeriesRootBoundFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial

namespace RootConstantNonzero

variable {L : Type} [Field L]

theorem order_unit_mul_pow {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end RootConstantNonzero

open RootConstantNonzero in
theorem root_constant_coeff_ne_zero : RootConstantNonzero := by
  intro L _ P y hP hunit hyRoot hy
  by_contra h0
  set m := y.order.toNat
  have hOrderEqM : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [hOrderEqM, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have hConstCoeffNeZero : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := order_unit_mul_pow (hConstCoeffNeZero k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) hOrderEqM k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk hkNeTrailingDegree
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm hkNeTrailingDegree)
      apply PowerSeries.coeff_of_lt_order
      rw [order_unit_mul_pow (hConstCoeffNeZero k hk) hOrderEqM k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [hyRoot, map_zero] at key
  exact key rfl

end ArithBounds.ProjectiveEstimates.LevelPolynomials
