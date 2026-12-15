/- Reading edition
Dehomogenizes a binary integer form F(x, y) to the univariate polynomial F(t, 1), proving
its evaluation, degree, coefficient, and nonvanishing properties, and deducing a small
integer j in [1, d+1] with F(-j, 1) != 0 for any squarefree homogeneous form of degree d.
-/

import P.Roth.R.RothParameterStatements

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues MvPolynomial

def binaryFormDehomogenize (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem binaryFormDehomogenize_eval (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (binaryFormDehomogenize F).eval t = evalBinaryPoly F t 1 := by
  unfold binaryFormDehomogenize evalBinaryPoly
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem homogeneous_binary_support_degree_sum {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem binaryFormDehomogenize_natDegree_le {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (binaryFormDehomogenize F).natDegree ≤ d := by
  unfold binaryFormDehomogenize
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := homogeneous_binary_support_degree_sum hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem binaryFormDehomogenize_coeff {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (binaryFormDehomogenize F).coeff (m 0) = F.coeff m := by
  unfold binaryFormDehomogenize
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hne
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply hne
      have h1 := homogeneous_binary_support_degree_sum hF hm
      have h2 := homogeneous_binary_support_degree_sum hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem binaryFormDehomogenize_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : binaryFormDehomogenize F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := binaryFormDehomogenize_coeff hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem exists_small_nonvanishing_negative_point {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeHomogeneousForm d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ evalBinaryPoly F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra hvanish
  push_neg at hvanish
  apply binaryFormDehomogenize_ne_zero hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (binaryFormDehomogenize F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [binaryFormDehomogenize_eval]
    have := hvanish ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (binaryFormDehomogenize_natDegree_le hF.1)

end ArithBounds.RothTheorem2
