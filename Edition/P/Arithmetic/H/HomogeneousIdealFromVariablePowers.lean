/- Reading edition
Shows that an ideal containing every variable’s kth power contains all homogeneous
polynomials of degree nk in n positive variables by examining monomial exponents.
-/

module
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial

theorem exists_exponent_ge_of_degree {n k : ℕ} (hn : 0 < n) (μ : Fin n →₀ ℕ) (hμ : μ.degree = n * k) :
    ∃ j, k ≤ μ j := by
  by_contra h
  push Not at h
  have hUnivNonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ j, μ j < ∑ _j : Fin n, k := Finset.sum_lt_sum_of_nonempty hUnivNonempty fun j _ => h j
  rw [← Finsupp.degree_eq_sum, hμ] at hlt
  simp at hlt

theorem monomial_mem_of_exponent_ge {K : Type} [Field K] {n k : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (hIndexJ : ∀ j, X j ^ k ∈ J) (μ : Fin n →₀ ℕ) (c : K) {j : Fin n} (hj : k ≤ μ j) : monomial μ c ∈ J := by
  have hle : Finsupp.single j k ≤ μ := Finsupp.single_le_iff.mpr hj
  have hμ : monomial μ c = X j ^ k * monomial (μ - Finsupp.single j k) c := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [hμ]
  exact J.mul_mem_right _ (hIndexJ j)

theorem homogeneous_mem_of_variable_powers : VariablePowersIdealContainment := by
  intro K _ n k J hn hIndexJ q hq
  rw [q.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have hd : μ.degree = n * k := by
    have := hq (mem_support_iff.mp hμ)
    rwa [Finsupp.degree_eq_weight_one]
  obtain ⟨j, hj⟩ := exists_exponent_ge_of_degree hn μ hd
  exact monomial_mem_of_exponent_ge J hIndexJ μ _ hj

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
