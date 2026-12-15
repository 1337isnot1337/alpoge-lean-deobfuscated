/- Reading edition
Combines auxiliary results to show that every well-formed rule system admits a pair of
natural numbers witnessing grade exposure.
-/

import P.Arithmetic.G.GaussianModelAndFrameSpreadReductionPart2
import P.Arithmetic.S.ScaleEvaluationAndResidueReductionPart2
import P.Arithmetic.S.ScaledWittDimensionComparisonPart2
import P.Arithmetic.I.InfiniteDepthModelFromPairedProcessesPart2
import P.Arithmetic.C.ConstraintReductionAndLimitComparisonPart2
import P.Arithmetic.L.LatticeRealizationByFiniteIndexBoundsPart2
import P.Arithmetic.R.RuleInequalityApproximationTransferPart2

namespace ArithmeticCore

theorem hRule : gradeExposedConj :=
  G.thresholds_of_frame_spread_inputs (G.witt_comparison_of_scale_compatibility G.scale_eval_compat_holds) (G.infinite_depth_model_of_adapted _)
    (G.limit_comparison_of_stage_comparison _) (G.lattice_realization _) (B.rule_system_approximation_transfer _)

end ArithmeticCore
