/- Reading edition
Assembles arithmetic data for regular divisors on varieties over number fields, builds a
concrete one-dimensional example with a regular divisor and two forms, and derives a
uniform number field abc statement.
-/

import P.Vojta.J.JumpIterateComputableBoundsPart2
import P.Vojta.U.UniformAbcFromSchemeHeight

namespace ArithmeticCore.V.SchemeSetting2
open SmoothProjModel

theorem arithmetic_data_of_regular_divisor : BoundedSchemeDataExists :=
  bounded_presentation_of_geometric_data (arithmetic_data_exists exists_integral_primitive_element theta_coords_generate
    differential_rank_eq_dim derivation_basis_exists nonvanishing_form_off_support theta_form_lift vanishing_ideal_fin_gen)
    differential_rank_eq_dim affine_chart_local_rings closed_point_specialization regular_params_span_differentials

theorem projective_line_example_data : IsStrictNormalCrossingsDivisor boundaryIdeal ∧
    (∀ i, projectiveLineModel.IsSaturatedForm boundaryIdeal 0 (lineForms i)) ∧
    (∃ (g : ℕ) (d : projectiveLineModel.ArithmeticData boundaryIdeal)
      (T : Fin projectiveLineModel.dim → Fin (projectiveLineModel.M + 1)), LogFormDataBounded g d T lineForms) ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ∃ (P : projectiveLineModel.RationalPoint2 (IntermediateField.adjoin ℚ {x})) (ξ : IntermediateField.adjoin ℚ {x}),
        (ξ : F) = x ∧ P.pt ∉ boundaryIdeal.support ∧ IsProjectiveReduction P projectiveLineModel.coord ![1, ξ] ∧
          IsProjectiveReduction P lineForms ![1, ξ] := by
  have chart := chart_sections_polynomial
  have chartData := boundary_equations_of_radical (boundary_radical_in_charts chart)
  have chartFamily : IsStrictNormalCrossingsDivisor boundaryIdeal := fun y =>
    ⟨regular_stalks_of_chart_sections chart y, boundary_parameters_of_chart_equations chart chartData y⟩
  obtain ⟨g, d, T, h⟩ := arithmetic_data_of_regular_divisor ℚ projectiveLineModel boundaryIdeal chartFamily _ lineForms
  refine ⟨chartFamily, line_log_forms_of_boundary_equations chartData, ⟨g, d, T, h.1, h.2.1, h.2.2.2⟩, fun F _ _ x h₀ h₁ => ?_⟩
  obtain ⟨P, s, hs, hP⟩ := affine_point_of_chart_sections chart F x
  exact ⟨P, _, rfl, avoid_boundary_of_chart_equations chartData _ P s _ hs hP (fun h => h₀ (congrArg Subtype.val h))
    (fun h => h₁ (congrArg Subtype.val h)), line_coordinates_and_forms_evaluation _ P s _ hs hP⟩

theorem uniform_abc_of_growth_bound (G : ℕ → ℕ) (h : SharpLogFormHeightBound G) : StatementData.UniformNumberFieldAbc :=
  uniform_abc_of_scheme_height (scheme_bound_of_bounded_presentation arithmetic_data_of_regular_divisor G h)

end ArithmeticCore.V.SchemeSetting2
