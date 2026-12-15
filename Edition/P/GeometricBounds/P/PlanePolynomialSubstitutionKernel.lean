/- Reading edition
Defines the plane polynomial, proves monicity and degree formulas before and after
specialization, and characterizes vanishing under substitution by divisibility by the
plane polynomial.
-/

import P.GeometricBounds.D.DistinctPoleResiduesAndCoefficients

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

def planePolynomial (u : WeightedPlaneAndMonicCoefficients k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : BelowDiagonalPairs k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def subst (φ f : A) : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f

theorem planePolynomial_map_eval (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) : (planePolynomial u).map (evalRingHom T) = u.F T := by
  simp only [planePolynomial, WeightedPlaneAndMonicCoefficients.F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C]

private theorem planePolynomial_eq_pow_add (u : WeightedPlaneAndMonicCoefficients k d) : planePolynomial u =
    X ^ k + (-C (X ^ (k + 1) : ℂ[X]) + ∑ p : BelowDiagonalPairs k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
  rw [planePolynomial, sub_eq_add_neg, add_assoc]

private theorem planePolynomial_tail_degree_lt (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) : (-C (X ^ (k + 1) : ℂ[X]) +
    ∑ p : BelowDiagonalPairs k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) : ℂ[X][X]).degree < k := by
  rw [← mem_degreeLT]
  refine add_mem (neg_mem ?_) (sum_mem fun p _ => ?_) <;> rw [mem_degreeLT]
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

theorem planePolynomial_monic (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) : (planePolynomial u).Monic := by
  rw [planePolynomial_eq_pow_add]
  exact monic_X_pow_add (planePolynomial_tail_degree_lt hk u)

theorem planePolynomial_natDegree (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) : (planePolynomial u).natDegree = k := by
  rw [planePolynomial_eq_pow_add, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact planePolynomial_tail_degree_lt hk u

theorem monic_F (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) : (u.F T).Monic := by
  rw [← planePolynomial_map_eval]
  exact (planePolynomial_monic hk u).map _

theorem natDegree_F (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) : (u.F T).natDegree = k := by
  rw [← planePolynomial_map_eval, (planePolynomial_monic hk u).natDegree_map, planePolynomial_natDegree hk]

theorem subst_planePolynomial (u : WeightedPlaneAndMonicCoefficients k d) (φ f : A) : subst φ f (planePolynomial u) = residualTerm u.1 φ f := by
  simp only [subst, planePolynomial, residualTerm, map_add, map_sub, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C,
    RingHom.coe_coe, aeval_X, aeval_C, Algebra.smul_def, mul_assoc]

theorem map_subst_eq_eval (x : A →ₐ[ℂ] ℂ) (φ f : A) (P : ℂ[X][X]) :
    x (subst φ f P) = (P.map (evalRingHom (x φ))).eval (x f) := by
  rw [subst, coe_eval₂RingHom, eval_map]
  refine (hom_eval₂ P _ (x : A →+* ℂ) f).trans ?_
  congr 1
  exact RingHom.ext fun q => algHom_aeval_eq_eval x φ q

theorem subst_eq_zero_iff_planePolynomial_dvd (hk : 0 < k) (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) (hu : residualTerm u.1 φ f = 0)
    (P : ℂ[X][X]) : subst φ f P = 0 ↔ planePolynomial u ∣ P := by
  have hm := planePolynomial_monic hk u
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, subst_planePolynomial, hu, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set r := P %ₘ planePolynomial u with hr
  have hrDegLt : r.natDegree < k := by
    have := natDegree_modByMonic_lt P hm fun e => by
      have := planePolynomial_natDegree hk u
      rw [e, natDegree_one] at this
      omega
    rwa [planePolynomial_natDegree hk] at this
  have h0 : subst φ f r = 0 := by
    rw [← modByMonic_add_div P (planePolynomial u), map_add, map_mul, subst_planePolynomial, hu, zero_mul, add_zero] at h
    exact h
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range' _ hrDegLt, Finset.sum_range] at h0
  have h1 := (distinct_poles_of_powers hf).projector_eq_zero_of_radius_lt (q := fun j : Fin k => r.coeff j) hφ (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, RingHom.coe_coe, coe_aeval2,
      Subalgebra.coe_zero] using congrArg Subtype.val h0)
  ext1 j
  by_cases hj : j < k
  · exact congrFun h1 ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end ArithmeticCore.MilnorWood2.LaurentBasics
