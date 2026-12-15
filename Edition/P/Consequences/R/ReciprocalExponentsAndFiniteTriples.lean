/- Reading edition
P.M69971 · What happens to the exponents 3, 3, 3?

The conclusion is that xᵖ + y^q = z^r has finitely many triples of values (xᵖ, y^q, z^r) with
x, y, z positive, gcd(x, y, z) = 1 and all exponents at least 3. It is the case A = B = C = 1
of P.M67388, which needs 1/p + 1/q + 1/r < 1.

If one exponent is at least 4, the sum is at most 1/3 + 1/3 + 1/4 = 11/12 (source lines
9–20). The only remaining case is p = q = r = 3, where the sum is exactly 1 and the abc
argument gives nothing. There Fermat's last theorem for exponent 3, taken from Mathlib, says
that there is no solution at all (lines 32–35).

The earlier statement is about integers. The map from triples of natural numbers to triples
of integers is injective, so the preimage of a finite set is finite (lines 24–27).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications
import Mathlib.NumberTheory.FLT.Three

public section

namespace ArithmeticResults

private lemma reciprocal_sum_lt_one_of_not_all_three {p q r : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (h : ¬(p = 3 ∧ q = 3 ∧ r = 3)) : (1 : ℚ) / p + 1 / q + 1 / r < 1 := by
  have bound {n : ℕ} (hn : 3 ≤ n) : (1 : ℚ) / n ≤ 1 / 3 := by
    gcongr
    exact_mod_cast hn
  have bound' {n : ℕ} (hn : 4 ≤ n) : (1 : ℚ) / n ≤ 1 / 4 := by
    gcongr
    exact_mod_cast hn
  rcases (by omega : 4 ≤ p ∨ 4 ≤ q ∨ 4 ≤ r) with h4 | h4 | h4
  · linarith [bound' h4, bound hq, bound hr]
  · linarith [bound hp, bound' h4, bound hr]
  · linarith [bound hp, bound hq, bound' h4]

theorem finite_triples_of_unit_coefficients : HighPowerSumFiniteOfFermatCatalan := by
  intro hForall
  refine ((hForall 1 1 1 one_ne_zero one_ne_zero one_ne_zero).preimage
    (f := fun t : ℕ × ℕ × ℕ => ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ))) ?_).subset ?_
  · intro a _ b _ h
    simp_all [Prod.ext_iff]
  rintro _ ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hg, he, rfl⟩
  refine ⟨x, y, z, p, q, r, by omega, by omega, by omega, ?_, by simp [hx.ne', hy.ne', hz.ne'],
    by simpa [Int.gcd_natCast_natCast] using hg, by simp only [one_mul]; exact_mod_cast he,
    by simp⟩
  by_cases h3 : p = 3 ∧ q = 3 ∧ r = 3
  · obtain ⟨rfl, rfl, rfl⟩ := h3
    exact absurd he (fermatLastTheoremThree x y z hx.ne' hy.ne' hz.ne')
  · exact reciprocal_sum_lt_one_of_not_all_three hp hq hr h3

end ArithmeticResults
