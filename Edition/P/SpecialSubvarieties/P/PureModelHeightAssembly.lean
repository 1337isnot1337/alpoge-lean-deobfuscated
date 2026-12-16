/- Reading edition
Combines a tower evaluation result with the common input to derive the pure model height
statement under the supplied hypothesis.
-/

import P.SpecialSubvarieties.M.ModelExistenceFromPairConstruction
import P.SpecialPoints.C.CompatibleProjectiveModelPairs

namespace MainResult2
theorem joint_input_consequence : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds → PureShimuraBounds2.existsModelWithBounds := fun h => ZilberPinkAssembly4.exists_model_with_bounds_of_pair h PureShimuraBounds2.ThetaEval.CongruenceCountingBounds.pair2
theorem importedPureModelHeightsProof : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds → PureShimuraBounds2.existsModelWithFullBounds := fun h => PureShimuraBounds2.ThetaEval.everyAtom.htSpec (PureShimuraBounds2.J.to_combined_input h) (joint_input_consequence h)
end MainResult2
