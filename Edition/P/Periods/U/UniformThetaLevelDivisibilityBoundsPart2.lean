/- Reading edition
Relates theta fibre determinants to derivative determinants and establishes two uniform
theta conditions at all positive multiples of suitable dimension-dependent levels.
-/

import P.Periods.A.AdmissibleLevelThreshold
import P.Periods.T.ThetaIdealRationalityAssembly
import P.AdditionalResults.N.NineModuleCoreAggregatorPart2

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

private theorem thetaFibreDeterminant_eq_div {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : sourceSiegel τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → ThetaCharacteristic g M) :
    thetaFibreDeterminant M f (τ, z) = thetaWronskianDet M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (thetaSeries M τ z (f s)) fun j =>
      fderiv ℂ (fun w => thetaSeries M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, thetaWronskianDet, ← e, thetaFibreDeterminant]
  congr 1
  ext s t
  cases t with
  | none => simp [thetaJetEntry, combinedThetaValue]
  | some j =>
    have d := ((differentiable_theta_series h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, thetaJetEntry, combinedThetaValue, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem theta_relation_ideal_descends : ThetaIdealBaseChangeEventually := by
  intro g
  refine ⟨levelBound5 g, ?_, fun M hM hd τ h L _ _ i y hy hζ => ((theta_ideal_constant_rationality g M hM hd).1 τ h L i y hy hζ).1.ge⟩
  unfold levelBound5 reductionConstant twiceFactorialPeriodBound
  positivity

theorem exists_uniform_theta_fibre_level : EventuallyRationalWronskianRelation := by
  intro g
  obtain ⟨N, hN, h⟩ := exists_admissible_level_multiple g
  refine ⟨N, hN, fun M hM hd f => ?_⟩
  obtain ⟨q, hq, e⟩ := (h M hM hd).2.1 f
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  rw [← thetaFibreDeterminant_eq_div hτ]
  convert e ((τ, z), s, t) hτ using 4
  ext r
  cases r <;> rfl

end PeriodLatticeRealization
