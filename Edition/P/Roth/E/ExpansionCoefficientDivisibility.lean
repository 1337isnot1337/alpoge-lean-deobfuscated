/- Reading edition
Shows that coefficients of the expansion in powers of uX + v inherit divisibility by h^(r
− pj) from a divisible expansion, using uniqueness of such expansions and coprimality.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.MonicPolynomialData

private theorem eq_zero_of_comp_linear_eq_zero {R : Type} [CommRing R] [IsDomain R] {u v : R} (hu : u ≠ 0)
    {D : Polynomial R} (hD : D.comp (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0) : D = 0 := by
  by_contra hNonzero
  have hdeg : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 := Polynomial.natDegree_linear hu
  have hLin2 : (Polynomial.C u * Polynomial.X + Polynomial.C v).leadingCoeff = u := by
    first
      | exact Polynomial.leadingCoeff_linear hu
      | (rw [Polynomial.leadingCoeff, hdeg]; simp)
  have hlc := Polynomial.leadingCoeff_comp (p := D) (q := Polynomial.C u * Polynomial.X + Polynomial.C v)
    (by rw [hdeg]; exact one_ne_zero)
  rw [hD, Polynomial.leadingCoeff_zero, hLin2] at hlc
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hNonzero) (pow_ne_zero _ hu) hlc.symm

private theorem pow_dvd_of_isRelPrime_mul2 {R : Type} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem expansion_coeffs_divisible : AffineCoefficientDivisibility := by
  classical
  intro p _ a b r T h u v c Q hu hIndependence hConstraint3 hc j hj
  haveI : DecompositionMonoid (BivariatePolynomial p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BivariatePolynomial p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BivariatePolynomial p); exact inferInstance)
  obtain ⟨s, w, n, c', -, hs, hConstMulLattice, hsAux4⟩ := hIndependence
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (by rw [hu0]; exact dvd_zero h) dvd_rfl
    exact (hh.pow _).dvd
  have key : (∑ i ∈ Finset.range (T + 1), Polynomial.C (s * c i) * Polynomial.X ^ i -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (u ^ T * c' i) * Polynomial.X ^ i : AuxiliaryPolynomial2 p) = 0 := by
    apply eq_zero_of_comp_linear_eq_zero (v := v) hu0
    simp only [Polynomial.comp, Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hc, ← hsAux4]
    ring
  have hj' := congrArg (fun P : AuxiliaryPolynomial2 p => P.coeff j) key
  simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_zero] at hj'
  rw [if_pos (Nat.lt_succ_of_le hj), sub_eq_zero] at hj'
  have hDivEq2 : h ^ (r - p * j) ∣ s * c j := by
    rw [hj']
    split_ifs
    · exact Dvd.dvd.mul_left (hConstMulLattice j) _
    · exact dvd_zero _
  exact pow_dvd_of_isRelPrime_mul2 (r - p * j) hs hDivEq2

end ArithmeticCore.Roth2.MonicPolynomialData
