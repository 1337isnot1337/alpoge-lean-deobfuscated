/- Reading edition
Combines filtration, local value, Busemann, relative height, and generic fiber estimates
to establish the full box estimates with constant 2000.
-/

import P.NumberFields.B.BoxDefectStatementsPart2
import P.NumberFields.L.LocalFiltrationAndBusemannEstimatesPart2
import P.NumberFields.R.RelativeHeightAwayFromPrimeBoundsPart2
import P.NumberFields.S.SaturatedFiltrationFiberBoundsPart2

namespace ArithmeticCore.NumberFields.BoxEstimates
open ArithmeticCore.NumberFields.SlopeEstimates

theorem box_estimates_of_components (sums2 : BoxDefectLowerBound) (hBoxAux5 : SubspaceDefectBounds) (step : StepDegreeLowerBound) (extension : BaseGradedFamilyBound)
    (invariant : LocalValueInvariance) (lipschitz : LocalContinuityBounds) (indicator : LocalValueScaledIndicator) (hIndicatorAux : LocalValueBoxSumUpperBound)
    (lines_mem_family : ConstrainedValueJoinDefectBound) (parameter_bounds : IntervalFiltrationValueBound) (upperRay : BusemannBoxSumLowerBound2) (cross : ScaledBusemannGramGapBound)
    (vertexData : RelativeHeightAwayBounds) (triangle : RelativeHeightAwayTriangle) (index : RelativeHeightAwayJoinMeetBounds)
    (of_dense : IntegralSupportDataExist) (height : HeightSumEstimate) (reduction : TowerExcessBound) (auxiliary_structure_of_components : PositiveEvaluationDegreeBound)
    (shapeData : PrimePowerFiberDistanceBound) (level : ExistsLevelRelativeHeightBound) : allDataBoxEstimates := fun A =>
  { nonneg := by norm_num
    box := ⟨sums2 A, hBoxAux5 A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, hIndicatorAux A, lines_mem_family A, parameter_bounds A, upperRay A, cross A⟩
    len := ⟨vertexData A, triangle A, index A⟩
    saturated_of_lift_base := ⟨of_dense A, @height A, @reduction A, @auxiliary_structure_of_components A, @shapeData A, @level A⟩ }

end ArithmeticCore.NumberFields.BoxEstimates
