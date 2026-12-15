/- Reading edition
Extracts Ackermann component bounds, combined explicit bounds, bounded coordinates,
explicit constants and the two variety statement from a common conditional result.
-/

import P.SpecialSubvarieties.Z.ZilberPinkHypothesisBundleProjections

namespace ZilberPinkCorollaries
theorem importedPureShimuraEffectiveBound : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.AckermannComponentBoundsForm := fun h => (TwoVarietyReduction.top h).combine_period_coordinate_bounds
theorem importedMixedShimuraEffectiveBound : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.CombinedExplicitBoundsForm := fun h => (TwoVarietyReduction.top h).mainStatement2
theorem auxiliary_statement : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.BoundedCoordinatesExist := fun h => (TwoVarietyReduction.top h).auxiliary_statement
theorem explicit_constants_form : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.UniformPointCoordinateBounds := fun h => (TwoVarietyReduction.top h).explicit_constants_form
theorem twoVarietyResultProof : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.importedTwoVarietyStatement := fun h => (TwoVarietyReduction.top h).twoVarietyResultProof
theorem closing_condition : AnalyticNumberTheoryHypotheses.OrthogonalToBoth → PureShimuraBounds2.CountingAndHeightBounds := fun h => (TwoVarietyReduction.top h).closing_condition
end ZilberPinkCorollaries
