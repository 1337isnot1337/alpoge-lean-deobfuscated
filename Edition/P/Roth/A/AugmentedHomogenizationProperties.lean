/- Reading edition
Evaluates homogenized integer polynomials at coordinate axes, shows irreducible
polynomials of degree at least two have nonzero constant term, and proves augmented
homogenization properties.
-/

module
public import P.Roth.R.RidoutReductionConditions
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

namespace ArithmeticCore.Roth2
open MvPolynomial

theorem eval_one_zero_homogenize_binary {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (homogenize5 d f)) = (f.coeff d : ℚ) := by
  rw [map_homogenize_rat_eq_sum, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi auxiliaryBlockCompatibility
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) auxiliaryBlockCompatibility
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']

theorem eval_zero_one_homogenize_binary (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (homogenize5 d f)) = (f.coeff 0 : ℚ) := by
  rw [map_homogenize_rat_eq_sum, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hiBound3
    simp [zero_pow hiBound3]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]

theorem eval_eq_zero_of_X_dvd {i : Fin 2} {v : Fin 2 → ℚ} (hWitness : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [hWitness]

theorem coeff_zero_ne_zero_of_irreducible {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (hDistLe5 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have hdeg := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree hfNeZero2, hd] at hdeg
  have h1 : d = 1 := by exact_mod_cast hdeg.symm
  omega

theorem augmented_homogenization_properties : AugmentedHomogenizationProperties := by
  intro d f hd hDistLe5 hirr
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr hfNeZero2
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast coeff_zero_ne_zero_of_irreducible hd hDistLe5 hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((homogenize_is_homogeneous6 hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (homogenize5 d f) with hG
    have hMapEq12 : MvPolynomial.map (Int.castRingHom ℚ) (augmentedHomogenization d f) = G * X 0 * X 1 := by
      simp [augmentedHomogenization, hG]
    rw [hMapEq12]
    have hXZero : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hGNonneg : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := eval_eq_zero_of_X_dvd (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, eval_zero_one_homogenize_binary] at this
      exact hc0 this
    have hGOne : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := eval_eq_zero_of_X_dvd (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, eval_one_zero_homogenize_binary hd.le] at this
        exact hlead this
      · have := eval_eq_zero_of_X_dvd (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have hSqfree : Squarefree G := squarefree_map_homogenize_of_irreducible hd hirr
    have hErrNonneg : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(hXZero.irreducible.isRelPrime_iff_not_dvd.mpr hGNonneg).symm, hSqfree, hXZero.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr hGOne).symm, hErrNonneg, hX1.squarefree⟩
  · have h := padded_tensor_homogenize d f
    unfold binaryCoeffNorm at h ⊢
    unfold augmentedHomogenization
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h

end ArithmeticCore.Roth2
