/- Reading edition
Combines symplectic action results to obtain uniform Siegel reduction and bound the number
of independent weighted homogeneous theta evaluations by polynomial growth in the weight.
-/

module
public import P.AbelianHeights.T.ThetaAnalysisAndWeightedRelations
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2
public import P.AbelianHeights.S.SiegelReductionByMaximalImaginaryDeterminant
public import P.AbelianHeights.M.MinkowskiReductionExistencePart2
public import P.AbelianHeights.M.MaximalImaginaryDeterminantAttained

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem exists_uniform_siegel_reduction : siegelReductionExists :=
  siegel_reduction_constant_exists symplectic_action_well_defined minkowski_reduction_exists
    max_imDet_attained

theorem weighted_theta_eval_card_bound : WeightedDimensionBound :=
  weighted_card_bound_of_reduction symplectic_action_well_defined exists_uniform_siegel_reduction

end ArithmeticCore.AbelianHeights2
