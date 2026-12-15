/- Reading edition
Combines projective line chart, boundary, specialization and arithmetic estimates to
derive uniform number field abc from the scheme top form height inequality.
-/

module
public import P.Vojta.P.ProjectiveLineCaseAssembly
public import P.Vojta.P.ProjectiveLineAffineCharts
public import P.Vojta.P.ProjectiveLineRegularStalks
public import P.Vojta.T.ThreePointBoundaryDivisor
public import P.Vojta.T.ThreePointBoundaryChartIdeals
public import P.Vojta.T.ThreePointBoundaryLocalParameters
public import P.Vojta.T.ThreePointLogarithmicDifferentials
public import P.Vojta.T.ThreePointDivisorStalkVanishing
public import P.Vojta.T.ThreePointTruncatedCountBound
public import P.Vojta.A.AffinePointOverGeneratedNumberField
public import P.Vojta.P.ProjectiveLineFormSpecialization
public import P.Vojta.A.AffinePointsAvoidThreePointBoundary
public import P.Vojta.P.PolynomialVanishingOnClosedSubsets
public import P.Vojta.A.AffineLogHeightEquality
public import P.Vojta.R.RadicalDiscriminantExtensionBound

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

theorem uniform_abc_of_scheme_height : UniformAbcOfSchemeHeight :=
  main_of_projective_line_statements chart_sections_polynomial regular_stalks_of_chart_sections
    boundary_radical_in_charts boundary_equations_of_radical
    boundary_parameters_of_chart_equations line_log_forms_of_boundary_equations
    three_point_divisor_stalk_vanishing count_bound_of_stalk_vanishing affine_point_of_chart_sections
    line_coordinates_and_forms_evaluation avoid_boundary_of_chart_equations closed_subset_poly_of_chart_sections
    log_height_one_pair_eq_affine radical_discriminant_extension_bound

end ArithmeticCore.V.SchemeSetting2
