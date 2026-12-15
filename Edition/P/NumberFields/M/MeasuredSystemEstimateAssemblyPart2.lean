/- Reading edition
Combines local valuation bounds and a prime decomposition of the logarithmic norm, then
assembles estimates using meet preservation and weighted join defect summability.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open ArithmeticCore.NumberFields.BoxEstimates

theorem powered_bound_of_assembly (assemble : PoweredBoundAssembly) (le : RelHeightUpper) (hAssemblyAux : LogNormFormula) : RelativeHeightAwayBounds :=
  assemble le hAssemblyAux

theorem triangle_of_assembly (assemble : TriangleAssembly) (lift_inf_compat : LiftInfCompat) (summable : JoinDefectSummable)
    (index_formula_away_from : JoinDefectSummable → JoinDefectAwayBound) (sup : JoinDefectSummable → RelHeightSup)
    (inf : LiftInfCompat → JoinDefectSummable → RelHeightInf) (lower : JoinDefectSummable → RelHeightLower) (hAssemblyAux : LogNormFormula) :
    RelativeHeightAwayJoinMeetBounds :=
  assemble (sup summable) (inf lift_inf_compat summable) (lower summable) hAssemblyAux (index_formula_away_from summable)

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
