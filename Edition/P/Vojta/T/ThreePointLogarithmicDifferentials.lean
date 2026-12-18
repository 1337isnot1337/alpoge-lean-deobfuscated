/- Reading edition
Uses the boundary equations on both projective line charts to verify the logarithmic form
condition for dt/(t(t−1)) and dt/(t−1).
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements
public import P.Vojta.R.RegularityOfAffineCoordinate
public import P.Vojta.P.ProjectiveLineStandardChartCover
public import P.Vojta.P.ProjectiveLineAffineCoordinateNonzero
public import P.Vojta.A.AffineCoordinateDifferentialNonzero

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry SmoothProjModel

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private lemma smul_exterior_one {k K : Type} [Field k] [Field K] [Algebra k K] (c : K)
    (v : Ω[K⁄k]) :
    c • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => v) =
      exteriorPower.ιMulti K 1 (fun _ : Fin 1 => c • v) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]

private lemma boundary_zero_smul_first_form {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (hSubOneNe : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (1 : K) • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [smul_exterior_one, smul_exterior_one, smul_smul, mul_inv_cancel₀ (mul_ne_zero ht hSubOneNe)]

private lemma boundary_zero_smul_second_form {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (hSubOneNe : t - 1 ≠ 0) :
    (t * (t - 1)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      t • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) := by
  rw [smul_exterior_one, smul_exterior_one, smul_smul, mul_assoc, mul_inv_cancel₀ hSubOneNe, mul_one]

private lemma boundary_one_smul_first_form {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (hSubOneNe : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t * (t - 1))⁻¹ • KaehlerDifferential.D k K t) =
      (-t⁻¹) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [smul_exterior_one, smul_exterior_one, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma boundary_one_smul_second_form {k K : Type} [Field k] [Field K] [Algebra k K] (t : K)
    (ht : t ≠ 0) (hSubOneNe : t - 1 ≠ 0) :
    (t⁻¹ * (1 - t⁻¹)) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => (t - 1)⁻¹ • KaehlerDifferential.D k K t) =
      (-1 : K) • exteriorPower.ιMulti K 1
        (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  rw [smul_exterior_one, smul_exterior_one, Derivation.leibniz_inv, smul_smul, smul_smul]
  congr 2
  funext
  congr 1
  field_simp

private lemma lineParameter_sub_one_ne_zero : lineParameter - 1 ≠ 0 := by
  intro h
  have h1 : lineParameter = 1 := sub_eq_zero.mp h
  apply affine_coord_differential_ne_zero
  change KaehlerDifferential.D ℚ projectiveLineModel.K lineParameter = 0
  rw [h1]
  exact Derivation.map_one_eq_zero _

private lemma aeval_binary_cubic {A : Type} [CommRing A] [Algebra ℚ A] (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (boundaryPoly.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [boundaryPoly]

private lemma chart_value_zero_eq_mul_sub_one :
    boundaryFn 0 = lineParameter * (lineParameter - 1) := by
  refine (aeval_binary_cubic (A := projectiveLineModel.K)
    (fun i => lineCoordinates i / lineCoordinates 0)).trans ?_
  change (1 : projectiveLineModel.K) / 1 * (lineParameter / 1) * (lineParameter / 1 - 1 / 1) = _
  ring

private lemma chart_value_one_eq_inv_mul_one_sub_inv :
    boundaryFn 1 = lineParameter⁻¹ * (1 - lineParameter⁻¹) := by
  have ht : lineParameter ≠ 0 := affine_coord_ne_zero
  refine (aeval_binary_cubic (A := projectiveLineModel.K)
    (fun i => lineCoordinates i / lineCoordinates 1)).trans ?_
  change (1 : projectiveLineModel.K) / lineParameter * (lineParameter / lineParameter) *
    (lineParameter / lineParameter - 1 / lineParameter) = _
  rw [div_self ht, one_div, mul_one]

theorem line_log_forms_of_boundary_equations : LineLogFormsOfBoundaryEquations := by
  intro heq i x
  have ht : lineParameter ≠ 0 := affine_coord_ne_zero
  have hSubOneNe : lineParameter - 1 ≠ 0 := lineParameter_sub_one_ne_zero
  rcases projective_line_charts_cover x with hx | hx
  · obtain ⟨h, hI, hg⟩ := heq 0
    obtain ⟨s, hs⟩ : IsRegularAt2 (X := projectiveLine) x affineCoordinate :=
      (affine_coord_regular_iff x).1.1 hx
    have hs' : algebraMap (projectiveLineModel.X.presheaf.stalk x) projectiveLineModel.K s =
        lineParameter := hs
    refine ⟨0, hx, lineAffineChart 0, hx, h, hI, ?_⟩
    have hg' : algebraMap (projectiveLineModel.X.presheaf.stalk x) projectiveLineModel.K
        (projectiveLineModel.X.presheaf.germ (lineAffineChart 0).1 x hx h) =
        lineParameter * (lineParameter - 1) := (hg x hx).trans chart_value_zero_eq_mul_sub_one
    rw [hg', pow_zero, mul_one]
    fin_cases i
    · refine ⟨1, fun _ => 1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_one, hs']
      exact boundary_zero_smul_first_form (k := ℚ) lineParameter ht hSubOneNe
    · refine ⟨1, fun _ => s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hs']
      exact boundary_zero_smul_second_form (k := ℚ) lineParameter hSubOneNe
  · obtain ⟨h, hI, hg⟩ := heq 1
    obtain ⟨s, hs⟩ : IsRegularAt2 (X := projectiveLine) x affineCoordinate⁻¹ :=
      (affine_coord_regular_iff x).2.1 hx
    have hs' : algebraMap (projectiveLineModel.X.presheaf.stalk x) projectiveLineModel.K s =
        lineParameter⁻¹ := hs
    refine ⟨1, hx, lineAffineChart 1, hx, h, hI, ?_⟩
    have hg' : algebraMap (projectiveLineModel.X.presheaf.stalk x) projectiveLineModel.K
        (projectiveLineModel.X.presheaf.germ (lineAffineChart 1).1 x hx h) =
        lineParameter⁻¹ * (1 - lineParameter⁻¹) := (hg x hx).trans chart_value_one_eq_inv_mul_one_sub_inv
    rw [hg', pow_zero, mul_one]
    have hns : algebraMap (projectiveLineModel.X.presheaf.stalk x) projectiveLineModel.K (-s) =
        -lineParameter⁻¹ :=
      ((algebraMap (projectiveLineModel.X.presheaf.stalk x) projectiveLineModel.K).map_neg
        s).trans (congrArg Neg.neg hs')
    fin_cases i
    · refine ⟨1, fun _ => -s, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, hns, hs']
      exact boundary_one_smul_first_form (k := ℚ) lineParameter ht hSubOneNe
    · refine ⟨1, fun _ => -1, fun _ _ => s, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, map_neg, map_one, hs']
      exact boundary_one_smul_second_form (k := ℚ) lineParameter ht hSubOneNe

end ArithmeticCore.V.SchemeSetting2
