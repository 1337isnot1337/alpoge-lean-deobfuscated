/- Reading edition
Proves homogeneous evaluation of polynomials is multiplicative for linear factors and
products of linear factors, and evaluates monomials as p1^m·p2^(N−m).
-/

module

public import P.Zeta.P.PresentationMatricesForLocalExpansion

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ZetaTheory.GridApproximation.Scatter.HomogeneousEvaluation

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone ZetaTheory.GridApproximation.Scatter
variable {L : Type} [Field L] [NumberField L]

theorem homogeneousEval_linear_mul (a c : 𝓞 L) (Q : (𝓞 L)[X]) (N : ℕ) (hQ : Q.natDegree ≤ N) (p : L × L) :
    evalHomogenized ((C a * X + C c) * Q) (N + 1) p = ((a : L) * p.1 + (c : L) * p.2) * evalHomogenized Q N p := by
  unfold evalHomogenized
  have e1 : ∀ i, ((((C a * X + C c) * Q).coeff i : 𝓞 L) : L) =
      (a : L) * (((X * Q).coeff i : 𝓞 L) : L) + (c : L) * ((Q.coeff i : 𝓞 L) : L) := by
    intro i
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul]
    push_cast; ring
  simp_rw [e1, add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_range_succ', coeff_X_mul_zero]
    simp only [coeff_X_mul]
    push_cast
    rw [mul_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  · rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < N + 1)]
    push_cast
    rw [mul_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show N + 1 - i = N - i + 1 by omega, pow_succ]
    ring

theorem homogeneousEval_prod_linear_mul {ι : Type} [DecidableEq ι] (a c : ι → 𝓞 L) (s : Finset ι) (R : (𝓞 L)[X]) (n : ℕ)
    (hR : R.natDegree ≤ n) (p : L × L) :
    evalHomogenized ((∏ w ∈ s, (C (a w) * X + C (c w))) * R) (s.card + n) p =
      (∏ w ∈ s, ((a w : L) * p.1 + (c w : L) * p.2)) * evalHomogenized R n p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    have hProdDegreeLe : ((∏ w ∈ s, (C (a w) * X + C (c w))) * R).natDegree ≤ s.card + n := by
      refine natDegree_mul_le.trans (add_le_add ?_ hR)
      have h0 := Polynomial.natDegree_prod_le (s := s) (f := fun w => C (a w) * X + C (c w))
      refine h0.trans ?_
      have h1 : ∀ w ∈ s, (C (a w) * X + C (c w)).natDegree ≤ 1 := fun w _ => natDegree_linear_le
      simpa using Finset.sum_le_sum h1
    rw [Finset.prod_insert hw, Finset.prod_insert hw, Finset.card_insert_of_notMem hw, mul_assoc,
      show s.card + 1 + n = (s.card + n) + 1 by omega, homogeneousEval_linear_mul _ _ _ _ hProdDegreeLe, ih, mul_assoc]

theorem homogeneousEval_X_pow (m N : ℕ) (hm : m ≤ N) (p : L × L) :
    evalHomogenized (X ^ m : (𝓞 L)[X]) N p = p.1 ^ m * p.2 ^ (N - m) := by
  unfold evalHomogenized
  rw [Finset.sum_eq_single m]
  · rw [coeff_X_pow_self]; push_cast; ring
  · intro i _ hi
    rw [coeff_X_pow, if_neg hi]; push_cast; ring
  · intro hm'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) hm'

end ZetaTheory.GridApproximation.Scatter.HomogeneousEvaluation
