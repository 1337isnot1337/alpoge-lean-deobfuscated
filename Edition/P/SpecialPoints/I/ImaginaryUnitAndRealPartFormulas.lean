/- Reading edition
Converts one-variable multivariate polynomials to univariate ones, shows i is a root of a
small integer polynomial, and expresses real and imaginary parts through complex
conjugation.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.EqualityExpansion
open MvPolynomial

theorem wittVariables {K : Type} [CommRing K] (Q : MvPolynomial Unit K) : ∃ p : Polynomial K, p.natDegree ≤ Q.totalDegree ∧
    (∀ i, p.coeff i = Q.coeff (.single () i)) ∧ ∀ t, p.eval t = eval (fun _ => t) Q := by
  have c : ∀ (Q : MvPolynomial Unit K) i, (aeval (fun _ => Polynomial.X) Q : Polynomial K).coeff i = Q.coeff (.single () i) := fun Q i => by
    induction Q using induction_on' with
    | monomial m a =>
      obtain ⟨n, rfl⟩ : ∃ n, m = .single () n := ⟨_, Finsupp.unique_single m⟩
      simp [aeval_monomial, coeff_monomial, Polynomial.coeff_X_pow, (Finsupp.single_injective ()).eq_iff, eq_comm]
    | add p q u v => simp [u, v]
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i h => (c Q i).trans (coeff_eq_zero_of_totalDegree_lt ?_), c Q, fun t => ?_⟩
  · rwa [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
  · induction Q using induction_on <;> simp [*]
theorem exists_poly_root_I {R : ℕ} (l : 2 ≤ R) :
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval Complex.I P = 0 :=
  ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le l, fun i => by
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> simp <;> omega, by simp⟩
theorem re_eq_add_conj_mul_inv (z : ℂ) : (z.re : ℂ) = (z + starRingEnd ℂ z) * ((2 : ℤ) : ℂ)⁻¹ := by
  rw [Complex.add_conj]; push_cast; ring
theorem projectiveImage_eq (z : ℂ) : z.im = (z * starRingEnd ℂ Complex.I).re := by simp

end PureShimuraBounds2.K.EqualityExpansion
