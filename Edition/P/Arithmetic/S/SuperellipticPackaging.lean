/- Reading edition
Proves that a squarefree superelliptic equation can be packaged as weighted curve data
with controlled heights, using an integer point where the polynomial does not vanish.
-/

import P.Arithmetic.P.PlaneCurveHeightBoundPipeline
import P.Arithmetic.C.CoefficientHouseSumsAndSubstitutions
import P.Arithmetic.S.SuperellipticIrreducibility
import P.Arithmetic.S.SuperellipticCommonDivisorDegree

namespace ArithmeticCore.ControlledApproximation
open D Polynomial

private theorem exists_nat_le_degree_eval_ne_zero {F : Type} [Field F] [CharZero F] {f : F[X]} (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

theorem superelliptic_packaging_add_two : D.SuperellipticHeightReduction (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have hFNeZero : f ≠ 0 := hf.ne_zero
  have hOneLeA : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hFDegreeCases : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, hJAux⟩ := exists_nat_le_degree_eval_ne_zero hFNeZero
  refine ⟨superellipticPolynomial f (a * N) N, 1, (j : F), 0, ⟨hOneLeA, hN, coord_dual_superelliptic_polynomial f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, irreducible_superelliptic_over_alg_closure hf hN1 hFDegreeCases haN, fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [total_degree_common_companion_dvd_eq_zero hf hN1 hFDegreeCases hJAux h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := nested_coeff_height_sum_superelliptic_le (N := N) hle hN1
    have hU : 0 ≤ univariateCoeffHeightSum f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : StatementData.ht (1 : F) = 0 := by simp [StatementData.ht, Height.logHeight₁_one]
    have h0 : multivariateCoeffHeightSum (0 : BinaryPolynomial F) = 0 := by simp [multivariateCoeffHeightSum]
    have hj' : StatementData.ht (j : F) ≤ m := by
      have h := ArithmeticCore.D.TranscendenceBasisAlgSize.ht_add_nat_cast_le (0 : F) j
      rw [zero_add, show StatementData.ht (0 : F) = 0 by simp [StatementData.ht, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [eval_superelliptic_polynomial hle, hst, sub_self]

end ArithmeticCore.ControlledApproximation
