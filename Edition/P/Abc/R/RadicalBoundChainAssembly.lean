/- Reading edition
Combines the certificate estimate, admissible parameters and certificate existence with a
further reduction to establish the chain of radical bounds.
-/

import P.Abc.P.ParameterChoiceExports

namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore

theorem large_case_of_prime_selection : RadicalBoundOfUniformSelection := by
  intro params par cert hCertAux B hB j hj
  obtain ⟨witness, hunit, hsize, hDepthOne⟩ := par j hj
  have hDepthPos : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (scaleParameter j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ scaleParameter j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have hRankDepthCond : HasCertificate (rankParameter j) (depth j) (degreeParameter j) (ambientDegree j)
      (PolynomialElimination.certificateDegreeBound 2 (depth j) (ambientDegree j)) :=
    cert _ _ _ (5 * scaleParameter j) _ _ hT hDepthPos (by omega) (by unfold ambientDegree; omega)
      (params (depthExponent j) (scaleParameter j) hunit)
  have hBAtDepthSucc := hB (PointIndex (rankParameter j)) (Fin 3) (IndexSet (rankParameter j)) (depth j + 1) 2
    (3 * rankParameter j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) hDepthOne (by omega)
  refine hCertAux j (rankParameter j) (depth j) (degreeParameter j) (ambientDegree j) _ (size j) _ (by omega)
    (by unfold rankParameter; omega) hDepthPos (by unfold ambientDegree; omega) witness le_rfl
    (by unfold cutoffAt; omega) hRankDepthCond ?_
  exact PrimeSelectionBound.mono hBAtDepthSucc (by unfold cutoffAt; omega) (by unfold cutoffAt; omega)

end ArithBounds.Abc.TwoStageMethod
