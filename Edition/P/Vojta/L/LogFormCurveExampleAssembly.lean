/- Reading edition
Proves log_form_curve_example, of the imported type LogFormCurveExample.
It applies projective_line_model_of_statements to projective_line_integral,
projective_line_proper, projective_line_smooth,
projective_line_charts_nonempty, projective_line_charts_cover,
affine_coord_ne_zero, affine_coord_regular_iff, chart_regular_functions,
affine_coord_differential_ne_zero, and exists_rational_point.
This file defines nothing else. The meaning of LogFormCurveExample is
fixed by the imported modules, not here.
-/

module
public import P.Vojta.P.ProjectiveLineAsVariety
public import P.Vojta.P.ProjectiveLineIntegrality
public import P.Vojta.P.ProjectiveLineProperness
public import P.Vojta.S.SmoothnessOfProjectiveLine
public import P.Vojta.P.ProjectiveLineChartNonemptiness
public import P.Vojta.P.ProjectiveLineStandardChartCover
public import P.Vojta.P.ProjectiveLineAffineCoordinateNonzero
public import P.Vojta.R.RegularityOfAffineCoordinate
public import P.Vojta.P.ProjectiveLineChartRegularFunctions
public import P.Vojta.A.AffineCoordinateDifferentialNonzero
public import P.Vojta.P.ProjectiveLineRationalPoint

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

theorem log_form_curve_example : LogFormCurveExample :=
  projective_line_model_of_statements projective_line_integral projective_line_proper projective_line_smooth
    projective_line_charts_nonempty projective_line_charts_cover affine_coord_ne_zero
    affine_coord_regular_iff chart_regular_functions affine_coord_differential_ne_zero
    exists_rational_point

end ArithmeticCore.V.SchemeSetting2
