/- Reading edition
Converts an integer polynomial in two variables to a nested univariate polynomial over a
characteristic zero field, preserving nonvanishing, evaluation, and degree bounds in each
variable.
-/

module

public import P.Consequences.R.RationalDistanceLineOrCircleReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial ArithmeticResults.Curves2

variable {K : Type} [Field K]

private def toBivariate3 (P : MvPolynomial (Fin 2) ℤ) : K[X][X] :=
  ∑ μ ∈ P.support, monomial (μ 1) (monomial (μ 0) (P.coeff μ : K))

private lemma to_bivariate_eq_equiv (P : MvPolynomial (Fin 2) ℤ) :
    toBivariate3 P = (Bivariate.equivMvPolynomial K).symm (P.map (Int.castRingHom K)) := by
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two,
    map_mul, map_mul, map_pow, map_pow, Bivariate.equivMvPolynomial_symm_C,
    Bivariate.equivMvPolynomial_symm_X_0, Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc,
    ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, eq_intCast]

private lemma to_bivariate_ne_zero [CharZero K] {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    (toBivariate3 P : K[X][X]) ≠ 0 := by
  rw [to_bivariate_eq_equiv, Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact fun h ↦ hP (MvPolynomial.map_injective _ (RingHom.injective_int _) (by simpa using h))

private lemma to_bivariate_evalEval (P : MvPolynomial (Fin 2) ℤ) (x y : K) :
    (toBivariate3 P).evalEval x y = MvPolynomial.aeval ![x, y] P := by
  have h : (aevalAeval x y).comp (Bivariate.equivMvPolynomial K).symm.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial_symm_X_0,
      Bivariate.equivMvPolynomial_symm_X_1]
  rw [to_bivariate_eq_equiv, ← coe_aevalAeval_eq_evalEval, ← algebraMap_int_eq,
    ← MvPolynomial.aeval_map_algebraMap K ![x, y] P, ← h]
  rfl

private lemma to_bivariate_degree_le {P : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hP : ∀ i, P.degreeOf i ≤ n) : DegreeLe2 (toBivariate3 P : K[X][X]) n := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_, fun j ↦ ?_⟩
  · exact (natDegree_monomial_le _).trans ((MvPolynomial.monomial_le_degreeOf 1 hμ).trans (hP 1))
  · rw [toBivariate3, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_
    rw [coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans
        ((MvPolynomial.monomial_le_degreeOf 0 hμ).trans (hP 0))
    · simp

theorem exists_bivariate_of_int_poly : IntegerPolyAsBivariate := fun _ _ _ P _ hP hPAux ↦
  ⟨toBivariate3 P, to_bivariate_ne_zero hP, to_bivariate_degree_le hPAux, to_bivariate_evalEval P⟩

end ArithmeticResults.HyperellipticHeights
