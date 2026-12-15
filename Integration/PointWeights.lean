import RationalAbc.WeightedPoint.PointWeights
import P.M46214

/-!
# Checking the standalone proof of P.M53227 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.WeightedPoint.PointWeights supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M53227 · lines 43–271 · adapted
-- Keep the factorization premise to check the original implication.
theorem point_and_weights : w403962.w233010.w854193.w232470 :=
  WeightedPoint.point_and_weights_of_factorization

end RationalAbcReading.Original
