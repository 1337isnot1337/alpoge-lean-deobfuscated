/- Reading edition
Relates line derivatives to Fréchet derivatives and expresses the theta fibre determinant
as a Jacobian divided by (2πi)^g, yielding a level condition for suitable divisible
levels.
-/

import P.Periods.A.AdmissibleLevelThreshold
import P.AbelianHeights.T.ThetaModulusRecoveryStatementsPart2
import P.AbelianHeights.T.ThetaSeriesDifferentiabilityFromPosDef

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

private theorem deriv_line_eq_fderiv {g : ℕ} {f : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (j : Fin g) :
    deriv (fun t : ℂ => f (z + Pi.single j t)) 0 = fderiv ℂ f z (Pi.single j 1) := by
  have hLineEq : (fun t : ℂ => z + Pi.single j t) = fun t => z + t • (Pi.single j 1 : Fin g → ℂ) := by
    funext t
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hd : HasDerivAt (fun t : ℂ => z + Pi.single j t) (Pi.single j 1) 0 := by
    rw [hLineEq]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin g → ℂ)).const_add z
  have hz : z + Pi.single j (0 : ℂ) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + Pi.single j (0 : ℂ)) := by
    rw [hz]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hd).deriv

private theorem fibreDet_eq_jacobian_div {g M : ℕ} (I : Option (Fin g) → ThetaCharacteristic g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) (hτ : sourceSiegel τ) :
    PeriodLatticeRealization.thetaFibreDeterminant M I (τ, z) =
      thetaWronskianDet M τ z I / (2 * Real.pi * Complex.I) ^ g := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have hMatrixEq : (of fun s t : Option (Fin g) =>
      PeriodLatticeRealization.thetaJetEntry M (τ, z) (.inr (I s)) (.inl (t.elim (.inl true) .inr))) =
      (of fun s t : Option (Fin g) => t.elim (thetaSeries M τ z (I s)) fun j =>
        fderiv ℂ (fun w => thetaSeries M τ w (I s)) z (Pi.single j 1)) *
        diagonal (fun t : Option (Fin g) => t.elim 1 fun _ => c⁻¹) := by
    ext s t
    rw [mul_diagonal]
    cases t with
    | none => simp [PeriodLatticeRealization.thetaJetEntry, PeriodLatticeRealization.combinedThetaValue]
    | some j =>
      have hdiff := theta_series_differentiable g M τ (I s) hτ z
      simp only [of_apply, Option.elim_some]
      rw [PeriodLatticeRealization.thetaJetEntry]
      simp only [PeriodLatticeRealization.combinedThetaValue, Sum.elim_inr]
      rw [deriv_line_eq_fderiv hdiff j, div_eq_mul_inv]
  unfold PeriodLatticeRealization.thetaFibreDeterminant thetaWronskianDet
  rw [hMatrixEq, det_mul, det_diagonal, Fintype.prod_option]
  simp [Finset.prod_const, div_eq_mul_inv]

theorem theta_jacobian_level_condition : EventuallyRationalWronskianRelation := by
  intro g
  obtain ⟨N, hN, h⟩ := PeriodLatticeRealization.exists_admissible_level_multiple g
  refine ⟨N, hN, fun M hM hd I => ?_⟩
  obtain ⟨q, hq, hrel⟩ := (h M hM hd).2.1 I
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  have hx : (fun r : PeriodLatticeRealization.ThetaRowIndex g M =>
      ((if r.isRight then t else s : ℂˣ) : ℂ) * PeriodLatticeRealization.combinedThetaValue M (τ, z) r) =
      Sum.elim (fun c => (s : ℂ) * thetaConstant M τ c)
        (fun c => (t : ℂ) * thetaSeries M τ z c) := by
    funext r
    cases r <;> simp [PeriodLatticeRealization.combinedThetaValue]
  have key := hrel ((τ, z), s, t) hτ
  simp only at key
  rw [hx, fibreDet_eq_jacobian_div I z hτ] at key
  exact key

end ArithmeticCore.AbelianHeights2
