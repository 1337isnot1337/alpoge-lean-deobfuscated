import RationalAbc.WeightedPoint.PolynomialBounds
import P.M46214

/-!
# Checking the standalone proof of P.M94397 against project 11

P.M46214 exports the original statement from P.M41697.
The proof in RationalAbc.WeightedPoint.PolynomialBounds supplies it directly.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M94397 · lines 78–103 · adapted
-- Bound degrees and coefficient heights for the relations and both stages.
theorem polynomial_bounds : w403962.w233010.w854193.w881079 :=
  WeightedPoint.polynomial_bounds

end RationalAbcReading.Original
