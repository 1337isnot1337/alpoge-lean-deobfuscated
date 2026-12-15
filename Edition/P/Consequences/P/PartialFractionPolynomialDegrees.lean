/- Reading edition
Proves monicity and exact degrees of the partial fraction numerator and denominator, then
verifies the cleared-denominator evaluation identity away from poles.
-/

module
public import P.Consequences.W.WeierstrassCoordinateLawsAndDivisionLattices

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {ι k : Type*} [Field k]

theorem partial_fraction_den_monic (a : ι → k) (s : Finset ι) : (partialFractionDenominator a s).Monic :=
  monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2

theorem partial_fraction_den_nat_degree (a : ι → k) (s : Finset ι) : (partialFractionDenominator a s).natDegree = 2 * s.card := by
  rw [partialFractionDenominator, natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2]
  simp [mul_comm]

private theorem numerator_summand_nat_degree_le (a c d : ι → k) (s : Finset ι) {t : ι} (ht : t ∈ s) :
    ((C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree ≤
      2 * s.card - 1 := by
  have h1 : (C (c t) + C (d t) * (X - C (a t))).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree = 2 * (s.card - 1) := by
    rw [← Finset.card_erase_of_mem ht]
    exact partial_fraction_den_nat_degree a (s.erase t)
  have h3 : 0 < s.card := Finset.card_pos.mpr ⟨t, ht⟩
  refine natDegree_mul_le.trans ?_
  omega

private theorem x_mul_den_nat_degree (a : ι → k) (s : Finset ι) :
    (X * partialFractionDenominator a s).natDegree = 2 * s.card + 1 := by
  rw [monic_X.natDegree_mul (partial_fraction_den_monic a s), natDegree_X, partial_fraction_den_nat_degree, add_comm]

private theorem correction_degree_lt_x_mul_den (a c d : ι → k) (s : Finset ι) :
    (∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).degree <
      (X * partialFractionDenominator a s).degree := by
  refine degree_lt_degree ?_
  rw [x_mul_den_nat_degree]
  refine (natDegree_sum_le_of_forall_le _ _ fun t ht => numerator_summand_nat_degree_le a c d s ht).trans_lt ?_
  omega

theorem partial_fraction_num_monic (a c d : ι → k) (s : Finset ι) : (partialFractionNumerator a c d s).Monic :=
  (monic_X.mul (partial_fraction_den_monic a s)).add_of_left (correction_degree_lt_x_mul_den a c d s)

theorem partial_fraction_num_nat_degree (a c d : ι → k) (s : Finset ι) :
    (partialFractionNumerator a c d s).natDegree = 2 * s.card + 1 := by
  rw [partialFractionNumerator, natDegree_add_eq_left_of_degree_lt (correction_degree_lt_x_mul_den a c d s),
    x_mul_den_nat_degree]

theorem partial_fraction_num_eval (a c d : ι → k) (s : Finset ι) {x : k} (hx : ∀ t ∈ s, x ≠ a t) :
    (partialFractionNumerator a c d s).eval x = (partialFractionDenominator a s).eval x * partialFractionMap a c d s x := by
  have hD : ∀ t ∈ s,
      (partialFractionDenominator a s).eval x = (∏ u ∈ s.erase t, (x - a u) ^ 2) * (x - a t) ^ 2 := by
    intro t ht
    simp only [partialFractionDenominator, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_erase_mul _ _ ht]
  simp only [partialFractionNumerator, partialFractionMap, eval_add, eval_mul, eval_X, eval_finsetSum, eval_prod, eval_pow,
    eval_sub, eval_C]
  rw [mul_add, mul_comm (eval x (partialFractionDenominator a s)) x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x - a t ≠ 0 := sub_ne_zero.mpr (hx t ht)
  rw [hD t ht]
  field_simp

end ArithmeticResults.DegreeTheory
