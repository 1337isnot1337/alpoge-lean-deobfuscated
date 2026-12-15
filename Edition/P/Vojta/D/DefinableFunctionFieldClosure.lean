/- Reading edition
Shows that uniformly definable families of function field elements over a definable curve
family are closed under pointwise addition, multiplication, and inversion.
-/

import P.Vojta.G.GradedCoefficientRepresentationOfFunctions
noncomputable section
namespace ArithmeticCore.Vojta
namespace GradedExistence
open MvPolynomial ValuedFunctionFields
open scoped Classical

section
variable (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hDegreeAxioms : degreeAxiomsHold) (hP : PlaneCurveCoordinateFacts) (hR : FiltrationDegreeBounds)
variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
include hD hT hDegreeAxioms hP hR

theorem definable_family_add (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    definableFunctionFamily Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, hShiftChain7, hDegLe91, hCoeffRep⟩ := exists_common_filtration_bound hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, heShift, he⟩ := hφ.1
  obtain ⟨e', hePrimeChain, hePrimeBound3⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, heShift.add hePrimeChain, fun π x =>
    ((hDegreeAxioms ℂ _).add _ _).trans (Nat.add_le_add (he π x) (hePrimeBound3 π x))⟩, ?_⟩
  have hPulled := hC.pull (pairCoeffProj Γ)
  have hShiftChain5 : ShiftChainCondition fun p => D ((pairCoeffProj Γ).par p) := hShiftChain7.comp (pairCoeffProj Γ).components2
  have v1 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (true, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (false, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (false, w)
  have hDefFamily : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x => x.1.2 := IsDefinableFamily.pull (hD.var _) (Hom.adjoinProj (withNatAndVariables Γ) _)
  have hSliceOneTrue := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 true
  have hSliceOneFalse := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 false
  have hSliceTwoTrue := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 true
  have hSliceTwoFalse := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 false
  have Z := fun {r} (hr : HasDefinableBivariateEvaluation (pairCoeffContext Γ) r) => definable_aeval_eq_zero hD hT hP hPulled hr
  refine UniformlyDefinable.congr (definable_exists_ext hD (Γ := withNatAndVariables Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (coordinateForm (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (coordinateForm (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, true, m)) * coordinateForm (D p.1) (fun m => v (false, false, m)) +
        coordinateForm (D p.1) (fun m => v (false, true, m)) * coordinateForm (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, false, m)) * coordinateForm (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).rationalEval p.2 x.2)
    (hD.and (definable_eq_fromCoeffs hD (hφ.pull (pairCoeffProj Γ)) hShiftChain5 v1) (hD.and (definable_eq_fromCoeffs hD (hψ.pull (pairCoeffProj Γ)) hShiftChain5 v2)
      (hD.and (hD.not (Z hSliceOneFalse)) (hD.and (hD.not (Z hSliceTwoFalse))
        (definable_ratio_eq hD hT hP hPulled (definable_bivariate_eval_add hT (definablePoly_mul hT hSliceOneTrue hSliceTwoFalse) (definablePoly_mul hT hSliceTwoTrue hSliceOneFalse)) (definablePoly_mul hT hSliceOneFalse hSliceTwoFalse)
          (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') hDefFamily true) (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') hDefFamily false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, hLeftDenomNe, hRightDenomNe⟩ := exists_common_coeff_rep hR hP (hn p.1 x.1) (hDegLe91 p.1 x.1) (hCoeffRep p.1 x.1)
    refine ⟨v, e1, e2, hLeftDenomNe, hRightDenomNe, ?_⟩
    rw [← h, e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, eq_comm, div_add_div_eq_iff hLeftDenomNe hRightDenomNe]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, hLeftDenomNe, hRightDenomNe, h⟩
    rw [e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, div_add_div_eq_iff hLeftDenomNe hRightDenomNe, ← h]
    simp only [map_add, map_mul]

theorem definable_family_mul (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    definableFunctionFamily Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, hShiftChain7, hDegLe91, hCoeffRep⟩ := exists_common_filtration_bound hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, heShift, he⟩ := hφ.1
  obtain ⟨e', hePrimeChain, hePrimeBound3⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, heShift.add hePrimeChain, fun π x =>
    ((hDegreeAxioms ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (hePrimeBound3 π x))⟩, ?_⟩
  have hPulled := hC.pull (pairCoeffProj Γ)
  have hShiftChain5 : ShiftChainCondition fun p => D ((pairCoeffProj Γ).par p) := hShiftChain7.comp (pairCoeffProj Γ).components2
  have v1 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (true, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (false, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (false, w)
  have hDefFamily : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x => x.1.2 := IsDefinableFamily.pull (hD.var _) (Hom.adjoinProj (withNatAndVariables Γ) _)
  have hSliceOneTrue := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 true
  have hSliceOneFalse := definablePoly_gridPoly_slice hD hP hShiftChain5 v1 false
  have hSliceTwoTrue := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 true
  have hSliceTwoFalse := definablePoly_gridPoly_slice hD hP hShiftChain5 v2 false
  refine UniformlyDefinable.congr (definable_exists_ext hD (Γ := withNatAndVariables Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, true, m)) * coordinateForm (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, false, m)) * coordinateForm (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).rationalEval p.2 x.2)
    (hD.and (definable_eq_fromCoeffs hD (hφ.pull (pairCoeffProj Γ)) hShiftChain5 v1) (hD.and (definable_eq_fromCoeffs hD (hψ.pull (pairCoeffProj Γ)) hShiftChain5 v2)
        (definable_ratio_eq hD hT hP hPulled (definablePoly_mul hT hSliceOneTrue hSliceTwoTrue) (definablePoly_mul hT hSliceOneFalse hSliceTwoFalse)
          (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') hDefFamily true) (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') hDefFamily false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := exists_common_coeff_rep hR hP (hn p.1 x.1) (hDegLe91 p.1 x.1) (hCoeffRep p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, PlaneCurveField.rationalEval, PlaneCurveField.rationalEval, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem definable_family_inv (hC : UniformlyFilteredDefinable Γ C) {φ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) : definableFunctionFamily Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, hShiftChain7, hDegLe91, -⟩ := exists_common_filtration_bound hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, heShift, he⟩ := hφ.1
  refine ⟨⟨e, heShift, fun π x => ((hDegreeAxioms ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have hPulled := hC.pull (pairCoeffProj Γ)
  have hShiftChain5 : ShiftChainCondition fun p => D ((pairCoeffProj Γ).par p) := hShiftChain7.comp (pairCoeffProj Γ).components2
  have v1 : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x w => x.2 (true, w) := definable_family_precomp (hD.var (Γ := withNatAndVariables Γ) fun _ => Bool × B) fun _ w => (true, w)
  have hDefFamily : IsDefinableFamily (pairCoeffContext Γ) (fun _ => B) fun _ x => x.1.2 := IsDefinableFamily.pull (hD.var _) (Hom.adjoinProj (withNatAndVariables Γ) _)
  refine UniformlyDefinable.congr (definable_exists_ext hD (Γ := withNatAndVariables Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).rationalEval (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (coordinateForm (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).rationalEval p.2 x.2)
    (hD.and (definable_eq_fromCoeffs hD (hφ.pull (pairCoeffProj Γ)) hShiftChain5 v1)
        (definable_ratio_eq hD hT hP hPulled (definablePoly_gridPoly_slice hD hP hShiftChain5 v1 false) (definablePoly_gridPoly_slice hD hP hShiftChain5 v1 true)
          (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') hDefFamily true) (definablePoly_gridPoly_slice hD hP (ShiftChainCondition.snd ShiftChainCondition.id') hDefFamily false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := exists_common_coeff_rep hR hP (hn p.1 x.1) (hDegLe91 p.1 x.1) (hDegLe91 p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, PlaneCurveField.rationalEval, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, PlaneCurveField.rationalEval, inv_div, ← h]

end
end GradedExistence
end ArithmeticCore.Vojta
