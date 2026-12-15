/- Reading edition
Establishes that the sum of absolute coefficients of integer multivariate polynomials is
subadditive, submultiplicative, nonincreasing under renaming, and equals one on variables
and |c| on constants.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

open MvPolynomial Finset

private lemma length_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) : coeffNatAbsSum P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold coeffNatAbsSum
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private lemma length_zero {σ : Type} : coeffNatAbsSum (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffNatAbsSum]

private lemma length_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNatAbsSum (P + Q) ≤ coeffNatAbsSum P + coeffNatAbsSum Q := by
  classical
  rw [length_eq_sum_of_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    length_eq_sum_of_support_subset P _ subset_union_left,
    length_eq_sum_of_support_subset Q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma length_sum_le {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    coeffNatAbsSum (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coeffNatAbsSum (P i) :=
  Finset.le_sum_of_subadditive coeffNatAbsSum length_zero.le length_add_le s P

private lemma length_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffNatAbsSum (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [coeffNatAbsSum]
  · simp [coeffNatAbsSum, support_monomial, hc, coeff_monomial]

private lemma length_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNatAbsSum (P * Q) ≤ coeffNatAbsSum P * coeffNatAbsSum Q := by
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [hPQ]
  refine (length_sum_le _ _).trans ?_
  calc ∑ a ∈ P.support, coeffNatAbsSum (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (length_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [length_monomial, Int.natAbs_mul]
    _ = coeffNatAbsSum P * coeffNatAbsSum Q := by
        rw [coeffNatAbsSum, coeffNatAbsSum, Finset.sum_mul_sum]

private lemma length_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffNatAbsSum (rename f P) ≤ coeffNatAbsSum P := by
  classical
  have hP : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, rename_monomial]
  rw [hP]
  refine (length_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [length_monomial]

theorem admissible_length_holds : CoeffNatAbsSumProperties := by
  intro σ τ f
  refine ⟨fun ι s P => length_sum_le s P, length_mul_le, length_rename_le f, fun c => ?_, fun i => ?_⟩
  · rw [← monomial_zero', length_monomial]
  · rw [X, length_monomial, Int.natAbs_one]

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
