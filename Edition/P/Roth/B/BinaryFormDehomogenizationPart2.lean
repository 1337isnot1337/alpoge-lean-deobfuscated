/- Reading edition
Dehomogenizes a binary form at its second coordinate and uses the degree bound to find a
nonzero evaluation among d + 1 negative integers.
-/

module
public import P.Roth.B.BinaryFormGrowthBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def dehomogenize9 (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem eval_dehomogenize6 (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (dehomogenize9 F).eval t = evalBinary F t 1 := by
  unfold dehomogenize9 evalBinary
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem support_exponents_sum_eq_degree2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem nat_degree_dehomogenize_le3 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (dehomogenize9 F).natDegree ≤ d := by
  unfold dehomogenize9
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := support_exponents_sum_eq_degree2 hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem coeff_dehomogenize_of_mem_support {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (dehomogenize9 F).coeff (m 0) = F.coeff m := by
  unfold dehomogenize9
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hMPrimeCond
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply hMPrimeCond
      have h1 := support_exponents_sum_eq_degree2 hF hm
      have h2 := support_exponents_sum_eq_degree2 hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem dehomogenize_ne_zero4 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : dehomogenize9 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := coeff_dehomogenize_of_mem_support hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem exists_neg_nat_eval_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeHomogeneousForm d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ evalBinary F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra imported_bound_spec
  push_neg at imported_bound_spec
  apply dehomogenize_ne_zero4 hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (dehomogenize9 F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [eval_dehomogenize6]
    have := imported_bound_spec ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (nat_degree_dehomogenize_le3 hF.1)

end ArithmeticCore.Roth2
