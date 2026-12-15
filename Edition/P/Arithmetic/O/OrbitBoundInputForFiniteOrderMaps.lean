/- Reading edition
Proves the orbit bound input by first showing that an automorphism with a vanishing power
has finite order, and then bounding orbit sizes on places.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem orbit_bound_statement : OrderBoundGoal := by
  intro _ hF hO L K _ _ _ _ X E φ e ζ d s hp
  have hφ : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hp.pos, hp.pow⟩
  obtain ⟨h, R, r1, -, hRSpec, -⟩ := hO L K X E φ e ζ d s hp
  have dg := hp.deg
  have d0 := hp.stability_of_bounds
  have t : ∀ Q ∈ R, 0 ≤ (1 - E Q) * orbitLength φ Q ∧ (1 - E Q) * orbitLength φ Q ≤ 5 * (d : ℤ) := fun Q hQ => by
    rcases hp.red Q with h0 | h0 <;> rw [h0]
    · have := (hF L K φ hφ Q ((hRSpec Q hQ).resolve_left (by omega))).1
      omega
    · omega
  have t1 := sum_nonneg fun Q hQ => (t Q hQ).1
  have t2 := sum_le_card_nsmul _ _ _ fun Q hQ => (t Q hQ).2
  rw [sum_sub_distrib, sum_const] at r1
  rw [nsmul_eq_mul] at r1 t2
  have n0 := Int.natCast_nonneg (orderOf φ)
  have k : (0 : ℤ) < 2 * h - 2 + R.card := by
    by_contra k
    have := mul_le_mul_of_nonneg_left (not_lt.1 k) n0
    linarith [(by omega : (0 : ℤ) < d)]
  have h1 := mul_le_mul_of_nonneg_right (by omega : 1 + 5 * (R.card : ℤ) ≤ 16 * (2 * h - 2 + R.card))
    (Int.natCast_nonneg d)
  have : (orderOf φ : ℤ) ≤ 16 * d := le_of_mul_le_mul_right (by linarith) k
  omega

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
