/- Reading edition
Evaluates generic chart polynomials at specialized integer data to recover coordinates,
coefficients, norms and transition ratios, then combines these identities to prove
vanishing and nonvanishing of the resulting rational resultants.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions
import P.AbelianHeights.C.CoordinateSpecializationLemmas

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AtlasAssembly CoordinateSpecialization

section Class

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

theorem mem_ideal_of_mem_generators {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hG : G ∈ 𝒞.idealGenerators) : G ∈ 𝒞.I := by
  have h := Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h]
  exact Submodule.subset_span hG

omit [NumberField L] [NumberField L'] in
theorem scaled_values_eq (Dc : AuxiliaryPointData 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Dc.trivialAbelianVariety t y = fun v =>
      algebraMap L L' Dc.s ^ Sum.elim (fun _ => 1) 𝒞.wt v * 𝒞.combineConeCoordinates t y v := by
  funext v
  rcases v with a | j <;> simp [AuxiliaryPointData.trivialAbelianVariety, Cone.scaledCoordinates, Cone.combineConeCoordinates]

omit [NumberField L] [NumberField L'] in
theorem scaled_values_ratio (D liftData4 : AuxiliaryPointData 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') (hs : D.s ≠ 0)
    (v : 𝒞.θ ⊕ 𝒞.η) :
    liftData4.trivialAbelianVariety t y v = algebraMap L L' (liftData4.s / D.s) ^ 𝒞.lossWeight v * D.trivialAbelianVariety t y v := by
  have hs' : algebraMap L L' D.s ≠ 0 := (map_ne_zero _).mpr hs
  rcases v with a | j <;> simp [AuxiliaryPointData.trivialAbelianVariety, Cone.scaledCoordinates, Cone.lossWeight, div_pow] <;>
    field_simp

theorem aeval_derivative_minpoly_ne_zero {K : Type} [Field K] [NumberField K] (θ : K) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ)) ≠ 0 := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)

variable (ζ : AtlasAssembly 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (c : Bool) (Dc : AuxiliaryPointData 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

theorem chart_eval_primitive_element (hd : Dc.EncodesScaledChart d₀ _ c t y ζ) :
    specializeEval ζ Dc.scalar5 (embeddingPoly c) = algebraMap L L' Dc.primElt :=
  specialize_eval_poly_of_coeffs ζ _ _ _ _ _ (fun k => by
    rw [tower_eval_hom_X, normalized_point_copy ζ (c := c) (l := embeddingCoord c k)
      (by simp [isCopyCoord, embeddingCoord])]) hd.2.2.2.1

theorem chart_eval_coordinate (hd : Dc.EncodesScaledChart d₀ _ c t y ζ) (v : 𝒞.θ ⊕ 𝒞.η) :
    specializeEval ζ Dc.scalar5 (coordinatePolynomial2 c v) = Dc.trivialAbelianVariety t y v := by
  rcases v with a | j
  · exact specialize_eval_base_element_poly ζ c _ _ _ _ _ _ (chart_eval_primitive_element ζ c Dc hd) (fun k => by
      rw [tower_eval_hom_X, normalized_point_copy ζ (c := c) (l := baseVarCoord c a k)
        (by simp [isCopyCoord, baseVarCoord])]) (hd.2.2.2.2.1 a)
  · exact specialize_eval_poly_of_coeffs ζ _ _ _ _ _ (fun k => by
      rw [tower_eval_hom_X, normalized_point_copy ζ (c := c) (l := extVarCoord c j k)
        (by simp [isCopyCoord, extVarCoord])]) (hd.2.2.2.2.2.1 j)

theorem chart_eval_leading_form (hd : Dc.EncodesScaledChart d₀ _ c t y ζ) :
    specializeEval ζ Dc.scalar5 (homogenizerPoly c) = Dc.G :=
  specialize_eval_poly_of_coeffs ζ _ _ _ _ _ (fun k => by
    rw [tower_eval_hom_X, normalized_point_copy ζ (c := c) (l := auxiliaryIndex c k)
      (by simp [isCopyCoord, auxiliaryIndex])]) hd.2.2.2.2.2.2.1

theorem chart_eval_coefficient (hd : Dc.EncodesScaledChart d₀ _ c t y ζ) (f : 𝒞.Φ) :
    specializeEval ζ Dc.scalar5 (formCoeffPoly c f) = Dc.A f :=
  specialize_eval_poly_of_coeffs ζ _ _ _ _ _ (fun k => by
    rw [tower_eval_hom_X, normalized_point_copy ζ (c := c) (l := formCoeffCoord c f k)
      (by simp [isCopyCoord, formCoeffCoord])]) (hd.2.2.2.2.2.2.2 f)

theorem norm_coeffs_vanish_of_root (θ : L')
    (hBelowFind : minpoly ℚ θ = monicPolynomialOfRatios _ (ζ (den c)) (fun k => ζ (extMinpolyCoeffCoord c k)))
    (h : Polynomial (CoordPoly 𝒞 d₀ (Module.finrank ℚ L'))) (hh : specializeEval ζ θ h = 0)
    (k : Fin (Module.finrank ℚ L')) : rationalSpecialization ζ (reducedCoords2 c h k) = 0 := by
  rw [reducedCoords2, map_remainderCoeff _ (defining_polynomial_monic2 c), map_defining_polynomial_eq_minpoly ζ c θ hBelowFind]
  exact remainder_coeff_eq_zero_of_aeval _ _ hh _

theorem resultant_det_eq_norm (θ : L') (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hBelowFind : minpoly ℚ θ = monicPolynomialOfRatios _ (ζ (den c)) (fun k => ζ (extMinpolyCoeffCoord c k)))
    (h : Polynomial (CoordPoly 𝒞 d₀ (Module.finrank ℚ L'))) :
    rationalSpecialization ζ (resultantDet (extMinpoly c) (Module.finrank ℚ L') h) =
      Algebra.norm ℚ (specializeEval ζ θ h) := by
  rw [map_remainder_coeff3 _ (defining_polynomial_monic2 c), map_defining_polynomial_eq_minpoly ζ c θ hBelowFind, norm_det_eq_algebra_norm hθ]
  rfl

theorem chart_eval_derivative_minpoly (hd : Dc.EncodesScaledChart d₀ _ c t y ζ) :
    specializeEval ζ Dc.scalar5 ((Polynomial.derivative (baseMinpoly c)).comp (embeddingPoly c)) =
      algebraMap L L' (Polynomial.aeval Dc.primElt (Polynomial.derivative (minpoly ℚ Dc.primElt))) := by
  rw [specialize_eval_comp, chart_eval_primitive_element ζ c Dc hd, ← Polynomial.derivative_map,
    base_minpoly_map_eq_minpoly ζ c Dc.primElt hd.2.2.1, Polynomial.aeval_algebraMap_apply]

theorem relation_coeffs_vanish (g : ℕ) (hWitness : Dc.isValidScaledChart g t y) (hd : Dc.EncodesScaledChart d₀ _ c t y ζ)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0)
    (i : CopyEquationIndex 𝒞 (Module.finrank ℚ L')) :
    rationalSpecialization ζ (copyEquation g c i) = 0 := by
  have hDecomp := chart_eval_coordinate ζ c Dc hd
  rcases i with k | ⟨G, k⟩ | k
  · refine norm_coeffs_vanish_of_root ζ c Dc.scalar5 hd.2.1 _ ?_ k
    rw [specialize_eval_comp, chart_eval_primitive_element ζ c Dc hd, base_minpoly_map_eq_minpoly ζ c Dc.primElt hd.2.2.1,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · refine norm_coeffs_vanish_of_root ζ c Dc.scalar5 hd.2.1 _ ?_ k
    rw [specialize_eval_aeval]
    simp only [hDecomp]
    rw [scaled_values_eq]
    exact aeval_weighted_scale_eq_zero2 _ _ _ 𝒞.I 𝒞.blockOfSubmodules hI G.1 (mem_ideal_of_mem_generators G.2)
  · refine norm_coeffs_vanish_of_root ζ c Dc.scalar5 hd.2.1 _ ?_ k
    simp only [map_sub, map_sum, map_mul, map_pow, specialize_eval_aeval, hDecomp,
      chart_eval_leading_form ζ c Dc hd, chart_eval_coefficient ζ c Dc hd]
    rw [hWitness.2.2.2.2, sub_self]

theorem height_coeff_eval_eq (g a : ℕ) (hWitness : Dc.isValidScaledChart g t y) (hd : Dc.EncodesScaledChart d₀ _ c t y ζ) :
    rationalSpecialization ζ (derivNormPower g a c) = Dc.derivativeScaleNormPower g a := by
  rw [derivNormPower, resultant_det_eq_norm ζ c Dc.scalar5 hWitness.1 hd.2.1, AuxiliaryPointData.derivativeScaleNormPower, map_pow,
    map_pow, map_mul, chart_eval_derivative_minpoly ζ c Dc hd, chart_eval_leading_form ζ c Dc hd]

theorem resultants_ne_zero (g : ℕ) (hWitness : Dc.isValidScaledChart g t y) (hd : Dc.EncodesScaledChart d₀ _ c t y ζ) :
    rationalSpecialization ζ (resultantDet (extMinpoly c) (Module.finrank ℚ L')
      (Polynomial.derivative (extMinpoly c))) ≠ 0 ∧
    rationalSpecialization ζ (resultantDet (extMinpoly c) (Module.finrank ℚ L')
      ((Polynomial.derivative (baseMinpoly c)).comp (embeddingPoly c))) ≠ 0 ∧
    rationalSpecialization ζ (resultantDet (extMinpoly c) (Module.finrank ℚ L') (homogenizerPoly c)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [resultant_det_eq_norm ζ c Dc.scalar5 hWitness.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff]
  · rw [specialize_eval_apply, ← Polynomial.derivative_map, map_defining_polynomial_eq_minpoly ζ c Dc.scalar5 hd.2.1]
    exact aeval_derivative_minpoly_ne_zero _
  · rw [chart_eval_derivative_minpoly ζ c Dc hd]
    exact (map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero _)
  · rw [chart_eval_leading_form ζ c Dc hd]
    exact hWitness.2.2.2.1

end Class

section Final

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] (ζ : AtlasAssembly 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (D liftData4 : AuxiliaryPointData 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

omit [NumberField L] [Algebra L L'] in
theorem chart_transition_forward (hx : encodesChartTransition d₀ _ D liftData4 ζ) :
    specializeEval ζ D.scalar5 transitionPoly = liftData4.scalar5 :=
  specialize_eval_poly_of_coeffs ζ _ _ _ _ _ (fun k => by
    rw [tower_eval_hom_X, normalized_point_transition ζ (l := transitionCoord k)
      (by simp [isTransitionCoord, transitionCoord])])
    hx.2.1

omit [NumberField L] [Algebra L L'] in
theorem chart_transition_backward (hx : encodesChartTransition d₀ _ D liftData4 ζ) :
    specializeEval ζ liftData4.scalar5 inverseTransitionPoly = D.scalar5 :=
  specialize_eval_poly_of_coeffs ζ _ _ _ _ _ (fun k => by
    rw [tower_eval_hom_X, normalized_point_transition ζ (l := inverseTransitionCoord k)
      (by simp [isTransitionCoord, inverseTransitionCoord])]) hx.2.2.1

theorem chart_eval_scale_ratio (hd : D.EncodesScaledChart d₀ _ true t y ζ)
    (hx : encodesChartTransition d₀ _ D liftData4 ζ) :
    specializeEval ζ D.scalar5 scalePoly = algebraMap L L' (liftData4.s / D.s) :=
  specialize_eval_base_element_poly ζ true _ _ _ _ _ _ (chart_eval_primitive_element ζ true D hd) (fun k => by
    rw [tower_eval_hom_X, normalized_point_transition ζ (l := scaleCoord2 k)
      (by simp [isTransitionCoord, scaleCoord2])])
    hx.2.2.2

theorem scale_ratio_norm_eval (g : ℕ) (hWitness : D.isValidScaledChart g t y) (hd : D.EncodesScaledChart d₀ _ true t y ζ)
    (hx : encodesChartTransition d₀ _ D liftData4 ζ) :
    rationalSpecialization ζ scaleNorm = Algebra.norm ℚ (algebraMap L L' (liftData4.s / D.s)) := by
  rw [scaleNorm, resultant_det_eq_norm ζ true D.scalar5 hWitness.1 hd.2.1,
    chart_eval_scale_ratio ζ D liftData4 hd hx]

theorem transition_coeffs_vanish (g : ℕ) (hWitness : D.isValidScaledChart g t y) (hd : D.EncodesScaledChart d₀ _ true t y ζ)
    (hReplicated : liftData4.EncodesScaledChart d₀ _ false t y ζ) (hx : encodesChartTransition d₀ _ D liftData4 ζ)
    (i : SharedEquationIndex 𝒞 (Module.finrank ℚ L')) : rationalSpecialization ζ (sharedEquation i) = 0 := by
  rcases i with k | k | ⟨v, k⟩
  · refine norm_coeffs_vanish_of_root ζ true D.scalar5 hd.2.1 _ ?_ k
    rw [specialize_eval_comp, chart_transition_forward ζ D liftData4 hx, map_defining_polynomial_eq_minpoly ζ false liftData4.scalar5 hReplicated.2.1,
      minpoly.aeval]
  · refine norm_coeffs_vanish_of_root ζ true D.scalar5 hd.2.1 _ ?_ k
    rw [map_sub, specialize_eval_comp, chart_transition_forward ζ D liftData4 hx, specialize_eval_X, ← specialize_eval_apply,
      chart_transition_backward ζ D liftData4 hx, sub_self]
  · refine norm_coeffs_vanish_of_root ζ true D.scalar5 hd.2.1 _ ?_ k
    rw [map_sub, map_mul, map_pow, specialize_eval_comp, chart_transition_forward ζ D liftData4 hx,
      ← specialize_eval_apply, chart_eval_coordinate ζ false liftData4 hReplicated, chart_eval_scale_ratio ζ D liftData4 hd hx,
      chart_eval_coordinate ζ true D hd, scaled_values_ratio D liftData4 t y hWitness.2.2.1, sub_self]

end Final

public theorem integral_specialization_assembly : ChartEncodingEquationValidity := by
  intro 𝒞 g e d a a' K a₀ α L L' _ _ _ _ _ t y D liftData4 S ζ hGood hD hDLe hd hReplicated hx hKey
  have h₁ : ζ (den true) ≠ 0 := hd.1.ne'
  have h₂ : ζ (den false) ≠ 0 := hReplicated.1.ne'
  have h₃ : ζ sharedDen ≠ 0 := hx.1.ne'
  have hEvalZero : ∀ E, rationalSpecialization ζ E = 0 → eval ζ (homogenizeAll E) = 0 := fun E hE => by
    obtain ⟨u, -, he⟩ := eval_homogenizeAll_eq_unit_mul ζ h₁ h₂ h₃ E
    have : ((eval ζ (homogenizeAll E) : ℤ) : ℚ) = 0 := by rw [he]; exact mul_eq_zero_of_right _ hE
    exact_mod_cast this
  have hEvalNeZero7 : ∀ E, rationalSpecialization ζ E ≠ 0 → eval ζ (homogenizeAll E) ≠ 0 := fun E hE h0 => by
    obtain ⟨u, hu, he⟩ := eval_homogenizeAll_eq_unit_mul ζ h₁ h₂ h₃ E
    rw [h0, Int.cast_zero] at he
    exact mul_ne_zero hu hE he.symm
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with ⟨c, i⟩ | i | i
    · cases c
      · exact hEvalZero _ (relation_coeffs_vanish ζ false liftData4 g hDLe hReplicated hGood.2.2.1 i)
      · exact hEvalZero _ (relation_coeffs_vanish ζ true D g hD hd hGood.2.2.1 i)
    · exact hEvalZero _ (transition_coeffs_vanish ζ D liftData4 g hD hd hReplicated hx i)
    · obtain ⟨hB, -, hX, -, hA, hAt, -, -⟩ := hKey
      fin_cases i
      · have hnum : rationalSpecialization ζ (trueSideTerm g e a a') = (ζ (den true) : ℚ) ^ a' *
            D.derivativeScaleNormPower g a * Algebra.norm ℚ (algebraMap L L' (liftData4.s / D.s)) ^
              (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat := by
          simp only [trueSideTerm, map_mul, map_pow, tower_eval_hom_X, normalized_point_den,
            height_coeff_eval_eq ζ true D g a hD hd, scale_ratio_norm_eval ζ D liftData4 g hD hd hx]
        have hden : rationalSpecialization ζ (falseSideTerm g e a a') = (ζ (den false) : ℚ) ^ a' *
            liftData4.derivativeScaleNormPower g a * Algebra.norm ℚ (algebraMap L L' (liftData4.s / D.s)) ^
              (normExponent2 (𝒞 := 𝒞) g e a).toNat := by
          simp only [falseSideTerm, map_mul, map_pow, tower_eval_hom_X, normalized_point_den,
            height_coeff_eval_eq ζ false liftData4 g a hDLe hReplicated, scale_ratio_norm_eval ζ D liftData4 g hD hd hx]
        have hDenNe : rationalSpecialization ζ (falseSideTerm g e a a') ≠ 0 := by
          rw [hden]
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h₂)) ?_)
            (pow_ne_zero _ ?_)
          · rw [AuxiliaryPointData.derivativeScaleNormPower]
            exact pow_ne_zero _ (by
              rw [Ne, Algebra.norm_eq_zero_iff]
              exact mul_ne_zero ((map_ne_zero _).mpr (aeval_derivative_minpoly_ne_zero _))
                hDLe.2.2.2.1)
          · rw [Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
            exact div_ne_zero hDLe.2.2.1 hD.2.2.1
        have hRatio : (ζ (stageFactor 0) : ℚ) / ζ (stageFactor 1) =
            rationalSpecialization ζ (trueSideTerm g e a a') / rationalSpecialization ζ (falseSideTerm g e a a') := by
          rw [hX, hnum, hden, chartNormRatio]
        have hB' : (ζ (stageFactor 1) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
        rw [div_eq_div_iff hB' hDenNe] at hRatio
        have key : ∀ A B k x z : ℚ, A * x = z * B → A * (k * x) - B * (k * z) = 0 :=
          fun A B k x z h => by linear_combination k * h
        have : ((eval ζ (stageEquation g e a a' 0) : ℤ) : ℚ) = 0 := by
          simp only [stageEquation, map_sub, map_mul, eval_X, Int.cast_sub, Int.cast_mul]
          rw [eval_homogenizeJointly ζ h₁ h₂ h₃, eval_homogenizeJointly ζ h₁ h₂ h₃,
            max_comm (maxMarkedDegree (isCopyCoord true) (trueSideTerm g e a a')),
            max_comm (maxMarkedDegree (isCopyCoord false) (trueSideTerm g e a a')),
            max_comm (maxMarkedDegree isTransitionCoord (trueSideTerm g e a a'))]
          exact key _ _ _ _ _ hRatio
        exact_mod_cast this
      · change eval ζ (stageEquation g e a a' 1) = 0
        simp only [stageEquation, map_sub, map_mul, eval_X, hA, sub_self]
      · change eval ζ (stageEquation g e a a' 2) = 0
        simp only [stageEquation, map_sub, map_add, map_mul, eval_X, map_one, hAt, sub_self]
  · have hT := resultants_ne_zero ζ true D g hD hd
    have hF := resultants_ne_zero ζ false liftData4 g hDLe hReplicated
    have hNormEval : rationalSpecialization ζ (resultantDet (extMinpoly true) (Module.finrank ℚ L')
        (coordinatePolynomial2 true (Sum.inl a₀))) ≠ 0 := by
      rw [resultant_det_eq_norm ζ true D.scalar5 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        chart_eval_coordinate ζ true D hd]
      exact (map_ne_zero _).mpr (mul_ne_zero hD.2.2.1 hGood.2.2.2.2.1)
    have hΔ : rationalSpecialization ζ (resultantDet (extMinpoly true) (Module.finrank ℚ L')
        (aeval (coordinatePolynomial2 true) (𝒞.Δ α))) ≠ 0 := by
      rw [resultant_det_eq_norm ζ true D.scalar5 hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        specialize_eval_aeval]
      simp only [chart_eval_coordinate ζ true D hd]
      rw [scaled_values_eq]
      obtain ⟨m, hm⟩ := 𝒞.homogeneous2 α
      rw [aeval_weighted_scale4 _ _ _ _ hm]
      exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hD.2.2.1)) hGood.2.2.2.1
    have hR : rationalSpecialization ζ scaleNorm ≠ 0 := by
      rw [scale_ratio_norm_eval ζ D liftData4 g hD hd hx, Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
      exact div_ne_zero hDLe.2.2.1 hD.2.2.1
    simp only [nondegeneracyPoly, map_mul, Fintype.prod_bool, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (hEvalNeZero7 _ hT.1) (hEvalNeZero7 _ hT.2.1)) (hEvalNeZero7 _ hT.2.2))
        (mul_ne_zero (mul_ne_zero (hEvalNeZero7 _ hF.1) (hEvalNeZero7 _ hF.2.1)) (hEvalNeZero7 _ hF.2.2))))
      (hEvalNeZero7 _ hNormEval)) (hEvalNeZero7 _ hΔ)) (hEvalNeZero7 _ hR)

end ArithmeticCore.AbelianHeights2
