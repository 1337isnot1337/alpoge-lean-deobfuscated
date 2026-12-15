/- Reading edition
Packages seven previously established assertions into a conjunction, including the
existence of Witt coordinate representatives and compatible lifts.
-/

import P.NumberFields.W.WittDualityLiftingPart4
import P.NumberFields.L.LabelSymmetryWittTransportPart4
import P.NumberFields.S.StageFrameValuationInvariancePart4
import P.NumberFields.G.GaussianWittActionApproximationPart4
import P.NumberFields.T.TranslatedPairDistanceReductionPart8
import P.NumberFields.A.AffineWeightedLatticeComparisonPart4
import P.NumberFields.W.WittComparisonFinalAssemblyPart4

namespace ArithmeticCore.NumberFields.CMFieldProperties2

theorem witt_lifting_results :
    wittDualityLiftingStatement ∧ asymptoticWittTransportStatement ∧ stageFrameInvariance ∧ gaussianWittActionApproximation ∧ translatedPairDistanceReduction ∧ latticeExpressionComparisonReduction ∧
      ScaledWittComparisonReduction :=
  ⟨WittCharacterDuality.witt_duality_lifting, HasLabelSymmetry.asymptotic_witt_transport, stage_frame_invariance, GaussianWittApproximation.gaussian_witt_action_approximation, translated_pair_distance_reduction2,
    lattice_expression_comparison_reduction, ScaledWittComparison.final_glue_reduction⟩

end ArithmeticCore.NumberFields.CMFieldProperties2
