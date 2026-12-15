/- Reading edition
Shows that dehomogenizing a homogeneous binary polynomial preserves degree and coefficient
height bounds because each resulting coefficient is zero or an original coefficient.
-/

module

public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open MvPolynomial ProjectiveDynamics SquarefreeHomogeneousForm

variable {F : Type} [Field F]

private theorem nat_degree_dehomogenize_le (P : MvPolynomial (Fin 2) F) :
    (dehomogenize4 P).natDegree ≤ P.totalDegree := by
  rw [dehomogenize_one_eq_sum_support]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem coeff_dehomogenize_eq_zero_or_coeff {n : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous n) (k : ℕ) :
    (dehomogenize4 P).coeff k = 0 ∨ ∃ m, (dehomogenize4 P).coeff k = P.coeff m := by
  rw [dehomogenize_one_eq_sum_support, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : ∃ m ∈ P.support, m 0 = k
  · obtain ⟨m, hm, rfl⟩ := h
    refine Or.inr ⟨m, ?_⟩
    rw [Finset.sum_eq_single m (fun m' hm' hNonzero => ite_eq_right fun h0 => hNonzero ?_) (absurd hm),
      ite_eq_left rfl]
    have h1 := hP (mem_support_iff.mp hm)
    have h2 := hP (mem_support_iff.mp hm')
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h1 h2
    ext i
    fin_cases i <;> simp <;> omega
  · exact Or.inl (Finset.sum_eq_zero fun m hm => ite_eq_right fun h' => h ⟨m, hm, h'.symm⟩)

theorem bounded_dehomogenize : DehomogenizationHeightBound := by
  intro g n F _ _ P hP hB
  refine ⟨(nat_degree_dehomogenize_le P).trans hB.1, fun k => ?_⟩
  rcases coeff_dehomogenize_eq_zero_or_coeff hP k with h | ⟨m, h⟩
  · rw [h, ht_zero]
    exact Nat.cast_nonneg g
  · rw [h]
    exact hB.2 m

end ArithmeticResults.HomogeneousMap
