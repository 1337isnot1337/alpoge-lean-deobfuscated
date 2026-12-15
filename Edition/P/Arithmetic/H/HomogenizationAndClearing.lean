/- Reading edition
Constructs homogenizations of multivariate polynomials agreeing on vectors with unit
leading coordinate, extends vanishing on normalized model points to non-homogeneous
relations, and clears denominators when composing polynomials with rational functions
sharing a denominator.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness

theorem exists_homogenization_eval_eq {k : Type} [Field k] {M : ℕ} (P : MvPolynomial (Fin (M + 1)) k)
    {d : ℕ} (hd : P.totalDegree ≤ d) : ∃ H : MvPolynomial (Fin (M + 1)) k, H.IsHomogeneous d ∧
      ∀ (S : Type) [CommRing S] [Algebra k S] (z : Fin (M + 1) → S), z 0 = 1 → aeval z H = aeval z P := by
  classical
  refine ⟨∑ s ∈ P.support, monomial s (P.coeff s) * X 0 ^ (d - s.degree), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    have hs' : s.degree ≤ d := (le_totalDegree hs).trans hd
    have h := (isHomogeneous_monomial (d := s) (P.coeff s) rfl).mul
      (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (d - s.degree))
    rwa [Nat.add_sub_cancel' hs'] at h
  · intro S _ _ z hz
    simp only [map_sum, map_mul, map_pow, aeval_X, hz, one_pow, mul_one]
    conv_rhs => rw [P.as_sum, map_sum]

theorem aeval_eq_zero_of_is_point_of {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K)
    {F : Type} [Field F] [Algebra k F] {r : Fin (Y.M + 1) → F} (hr : IsPointOf2 Y r) (hr0 : r 0 = 1)
    {P : MvPolynomial (Fin (Y.M + 1)) k} (hP : aeval Y.x P = 0) : aeval r P = 0 := by
  obtain ⟨H, hH, hProductAux5⟩ := exists_homogenization_eval_eq P le_rfl
  rw [← hProductAux5 F r hr0]
  exact hr.2 H _ hH (by rw [hProductAux5 K Y.x Y.x_zero]; exact hP)

theorem exists_cleared_rational_composition {k σ ι : Type} [Field k] (A : MvPolynomial ι k) {D : ℕ}
    (hD : A.totalDegree ≤ D) (Q₀ : MvPolynomial σ k) (Q : ι → MvPolynomial σ k) :
    ∃ H : MvPolynomial σ k, ∀ (S : Type) [Field S] [Algebra k S] (z : σ → S), aeval z Q₀ ≠ 0 →
      aeval z H = aeval z Q₀ ^ D * aeval (fun i => aeval z (Q i) / aeval z Q₀) A := by
  classical
  refine ⟨∑ s ∈ A.support, C (A.coeff s) * (∏ i ∈ s.support, Q i ^ s i) * Q₀ ^ (D - s.degree), ?_⟩
  intro S _ _ z hz
  conv_rhs => rw [A.as_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_C, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s.degree ≤ D := (le_totalDegree hs).trans hD
  rw [Finsupp.prod]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  rw [← Nat.sub_add_cancel hs', pow_add, Nat.add_sub_cancel]
  field_simp

end ArithmeticCore.ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness
