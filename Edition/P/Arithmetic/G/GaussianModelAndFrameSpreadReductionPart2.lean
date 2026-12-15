/- Reading edition
Obtains a Gaussian filtration model from an existence witness and combines five frame
spread hypotheses to establish the required threshold existence statement.
-/

import P.Arithmetic.T.ThresholdExistenceFromFrameHypothesesPart2
import P.Arithmetic.A.AdaptedFramesFromGaussianFiltrationsPart2
import P.Auxiliary.H.HardFineApproximationTheoremPart2
import P.SpecialSubvarieties.F.FourModuleCombinedImport

namespace ArithmeticCore.G
open AuxiliaryTheory

theorem bounded_plane_model_exists2 : HasGaussianFiltrationModel :=
  let ⟨c⟩ := SignedSumProduct.hard_fine_approx.minimalFlatData_nonempty
  PlanarValuation.transportModel c

theorem thresholds_of_frame_spread_inputs (hD : StageDimensionComparison CoordinateModels.frameSpreadPredicate) (hW : ModelExistenceOfAdapted CoordinateModels.frameSpreadPredicate)
    (hA : LimitComparisonOfStageComparison CoordinateModels.frameSpreadPredicate) (hR : RuleEvaluationBound CoordinateModels.frameSpreadPredicate) (hB : RuleTransferOfLatticeEstimates CoordinateModels.frameSpreadPredicate) : gradeExposedConj :=
  thresholds_of_adapted_frame_inputs (fun R _ => adapted_of_gaussian_filtration bounded_plane_model_exists2 R) hD hW hA hR hB

end ArithmeticCore.G
