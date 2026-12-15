/- Reading edition
Bounds each coefficient height of a polynomial product by applying a finite sum estimate
to the convolution of the two coefficient families.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Polynomial StatementData

private theorem ht_sum_le_sum_add_log_two2 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

theorem ht_mul_coeff_le : ProductHeightBound := by
  intro F _ _ p p' e e' H H' hH hHPrime hp hp' hpc hpPrimeCompat n
  have hpos : 0 ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') := by positivity
  by_cases hn : n ≤ e + e'
  · rw [coeff_mul]
    refine (ht_sum_le_sum_add_log_two2 _ _).trans ?_
    have hLogTwoLtOne : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hTermBound : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2 ≤ 1 + H + H' := by
      intro x _
      linarith [ht_mul_le (p.coeff x.1) (p'.coeff x.2), hpc x.1, hpPrimeCompat x.2]
    have hNLe : (n : ℝ) + 1 ≤ ((e : ℝ) + e' + 2) ^ 2 := by
      have h1 : (n : ℝ) ≤ e + e' := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ e + e' := by positivity
      nlinarith
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2)
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (1 + H + H') := Finset.sum_le_sum hTermBound
      _ = ((n : ℝ) + 1) * (1 + H + H') := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') :=
        mul_le_mul_of_nonneg_right hNLe (by linarith)
  · replace hn := Nat.lt_of_not_le hn
    have hDegLt : (p * p').natDegree < n :=
      lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hp')) hn
    rw [coeff_eq_zero_of_natDegree_lt hDegLt, ht_zero]
    exact hpos

end ArithmeticResults.Curves2
