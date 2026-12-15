/- Reading edition
Combines a nonzero resultant Bézout identity with coefficient bounds for the polynomial
and its derivative to bound the resulting integer by the reduced discriminant size.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

namespace BoundedDerivativeBezout2

private lemma abs_coeff_le_mul_height {f : ℤ[X]} {r H : ℕ} (hr : 1 ≤ r) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |f.coeff i| ≤ ((r * H : ℕ) : ℤ) :=
  (hH i).trans (by exact_mod_cast Nat.le_mul_of_pos_left H hr)

private lemma abs_derivative_coeff_le_degree_mul {f : ℤ[X]} {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(derivative f).coeff i| ≤ ((f.natDegree * H : ℕ) : ℤ) := by
  rw [coeff_derivative]
  by_cases hi : f.natDegree < i + 1
  · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul, abs_zero]
    positivity
  · rw [not_lt] at hi
    have h1 : |((i : ℤ) + 1)| = ((i + 1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : ((i + 1 : ℕ) : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hi
    calc |f.coeff (i + 1) * ((i : ℤ) + 1)| = |f.coeff (i + 1)| * ((i + 1 : ℕ) : ℤ) := by
          rw [abs_mul, h1]
      _ ≤ (H : ℤ) * (f.natDegree : ℤ) :=
          mul_le_mul (hH _) h2 (by positivity) (by positivity)
      _ = ((f.natDegree * H : ℕ) : ℤ) := by push_cast; ring

private lemma factorial_mul_pow_le_factorialPowerBound (r H : ℕ) :
    (r + (r - 1)).factorial * (r * H) ^ (r + (r - 1)) ≤ factorialPowerBound2 r H := by
  unfold factorialPowerBound2
  have hle : r + (r - 1) ≤ 2 * r := by omega
  refine Nat.mul_le_mul (Nat.factorial_le hle) ?_
  calc (r * H) ^ (r + (r - 1)) ≤ (r * H + 1) ^ (r + (r - 1)) := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (r * H + 1) ^ (2 * r) := Nat.pow_le_pow_right (Nat.succ_pos _) hle

end BoundedDerivativeBezout2

open BoundedDerivativeBezout2 in
theorem bounded_derivative_bezout2 (hB : NonzeroDerivativeResultantBezout) (hA : ResultantAbsBound) : BoundedDerivativeBezout2 := by
  intro f hsep hr H hH
  obtain ⟨hNonzero, u, w, huw⟩ := hB f hsep hr
  refine ⟨u, w, _, hNonzero, ?_, huw⟩
  have hD := hA f (derivative f) f.natDegree (f.natDegree - 1) (f.natDegree * H) le_rfl
    (natDegree_derivative_le f) (abs_coeff_le_mul_height hr hH) (abs_derivative_coeff_le_degree_mul hH)
  exact hD.trans (by exact_mod_cast factorial_mul_pow_le_factorialPowerBound f.natDegree H)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
