/- Reading edition
States that the block minor bound with parameters e, B, C implies both the general
weighted family inequality and the plane curve inequality with lifted constants.
-/

import P.Arithmetic.W.WeightedCopyFamilyStatements
import P.Vojta.B.BlockSystemsAndGenericCoordinateModels

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open WeightedHeightBounds StatementData NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations

def ExplicitInequalities2 : Prop := ∀ unitEdge 𝒟 e B C, weightedMinorHeightBound unitEdge 𝒟 e B C →
  tangentFormHeightBound unitEdge 𝒟 (liftedBound e) (lift e B) (lift e C) ∧
      planeCurveHeightBound2 unitEdge 𝒟 (liftedBound e) (lift e B) (lift e C)

end ArithmeticCore.WeightedCopyFamily
