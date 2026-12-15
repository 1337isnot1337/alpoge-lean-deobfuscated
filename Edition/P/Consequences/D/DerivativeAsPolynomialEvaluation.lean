/- Reading edition
Shows the directional derivative of the weighted torsion ℘ product equals evaluation of
the derivative polynomial at ℘ values, using the Leibniz formula and polynomial
expressions for ℘ derivatives.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

open StatementData MvPolynomial

variable {p : ℕ}

private lemma torsionPoint_zero (Λ : PeriodPair) : torsionLift Λ (0 : Fin 2 → ZMod 2) = 0 := by
  simp [torsionLift]

private lemma aeval_rename_weierstrassVarMap (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p)
    (P : MvPolynomial (Fin 3) ℤ) :
    aeval (torsionValueEval Λ) (rename (weierstrassVarMap h a) P) =
      aeval ![Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a), Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a),
        Λ.g₂ / 2] P := by
  have hWitness : torsionValueEval Λ ∘ weierstrassVarMap h a = ![Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a),
      Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a), Λ.g₂ / 2] := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename, hWitness]

private lemma aeval_second_deriv_sum_poly [NeZero p] (Λ : PeriodPair) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aeval (torsionValueEval Λ) (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none) :
        MvPolynomial (TorsionValueIndex p) ℤ) =
      ∑ i, (b i : ℂ) * torsionSecondDerivativeSum Λ (S i m) := by
  simp [torsionSecondDerivativeSum, torsionValueEval, halfPeriodAddTorsionLift, torsionPoint_zero]

theorem polynomial_value_step_holds : PolynomialValueStep := by
  intro hDepth hComp9 p _ Λ Q N S b a k hp hQ
  rw [hComp9 p Λ _ _ k hp, derivativePolynomial, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_second_deriv_sum_poly, map_sum]
  congr 1
  · simp [Finset.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, aeval_rename_weierstrassVarMap, aeval_rename_weierstrassVarMap,
      ← hQ _ _ (hDepth p Λ (m 0) hp).1, ← hQ _ _ (hDepth p Λ (m 1) hp).2]
    simp [mul_assoc]

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
