/- Reading edition
Bounds polynomials with natural coefficients on real and natural inputs using exponents
controlled by their values at two.
-/

import P.PureShimura.P.PolynomialBoundsAndCongruenceTransport

set_option autoImplicit false
namespace PureShimuraBounds2.Setup6
open Polynomial
theorem aeval_add_one_le_pow_and_nonneg (f : ℕ[X]) {x : ℝ} (h : 2 ≤ x) : aeval x f + 1 ≤ x ^ f.eval 2 ∧ 0 ≤ aeval x f := by
  induction f using Polynomial.induction_on' with
  | add p q a b =>
    rw [map_add, eval_add, pow_add]
    exact ⟨le_trans (by nlinarith [mul_nonneg a.2 b.2]) (mul_le_mul a.1 b.1 (by linarith) (by positivity)), add_nonneg a.2 b.2⟩
  | monomial k a =>
    have o : 1 ≤ x ^ k := one_le_pow₀ (by linarith)
    rw [aeval_monomial, eval_monomial, eq_natCast, pow_mul', add_comm]
    exact ⟨(one_add_mul_le_pow (by linarith) a).trans (pow_le_pow_left₀ (by linarith) (le_trans (by rw [pow_succ]; nlinarith)
      (pow_le_pow_right₀ (by linarith) (Nat.lt_two_pow_self (n := k)))) a), by positivity⟩
theorem exists_aeval_power_bound (f : ℕ[X]) : ∃ e ≤ f.eval 2, ∀ x : ℝ, 2 ≤ x → aeval x f ≤ x ^ e := ⟨_, le_rfl, fun _ h => by linarith [(aeval_add_one_le_pow_and_nonneg f h).1]⟩
theorem norm_eval_le_monomial_bound (f : ℕ[X]) {T : ℕ} {x : ℝ} (h : T ≤ x) : f.eval T ≤ aeval x f := by
  induction f using Polynomial.induction_on' with
  | add p q a b => rw [map_add, eval_add, Nat.cast_add]; exact add_le_add a b
  | monomial k a => rw [aeval_monomial, eval_monomial, eq_natCast]; push_cast; gcongr
theorem exists_shifted_power_bound_of_poly {f : ℕ → ℕ} (a : PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.PolynomiallyBounded f) : ∃ c ≤ f 2, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c :=
  a.elim fun p a => ⟨_, le_rfl, fun T s o l => by
    rw [a, a]; linarith [norm_eval_le_monomial_bound p (l.trans (by linarith : s + 1 ≤ s + 2)), (aeval_add_one_le_pow_and_nonneg p (by linarith : 2 ≤ s + 2)).1]⟩
theorem exists_eval_shifted_power_bound (p : ℕ[X]) : ∃ c ≤ p.eval 2, ∀ T : ℕ, p.eval T ≤ (T + 2) ^ c :=
  (exists_shifted_power_bound_of_poly ⟨p, fun _ => rfl⟩).imp fun _ h => ⟨h.1, fun T => by exact_mod_cast h.2 T T T.cast_nonneg (by linarith)⟩
end PureShimuraBounds2.Setup6
