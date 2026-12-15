/- Reading edition
Expresses the evaluation of an integer polynomial under a complex embedding as a finite
sum of embedded powers multiplied by integer coefficients.
-/

module
public import P.Roth.P.PolynomialApproximationEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem aeval_eq_sum_embedded_powers : PolynomialEvaluationExpansion := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [powerVector, coefficientVector, map_pow, zsmul_eq_mul, mul_comm]

end ArithmeticCore.Roth2.Subspace2
