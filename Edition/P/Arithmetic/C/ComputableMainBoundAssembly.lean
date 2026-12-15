/- Reading edition
Combines computability of input bound functions with integer vanishing, number-field
reduction, threshold, and Witt nonvanishing hypotheses to prove the existence of a
computable main bound.
-/

import P.Arithmetic.C.ComputabilityOfCombinedParameterFunction

namespace ArithmeticCore.D

theorem computable_main_bound_of_inputs {B importedBlockSize : ℕ → ℕ} {hCompatR2 : ℕ → ℕ → ℕ → ℕ} (hE : combinedParameterComputability) (modelInst : Computable B)
    (hRangeAux2 : Computable importedBlockSize) (cc : Computable fun q : ℕ × ℕ × ℕ => hCompatR2 q.1 q.2.1 q.2.2) (hB : uniformIntegerVanishing B)
    (hO : numberFieldVanishingReduction importedBlockSize) (hF : HeightBoundStatement hCompatR2) (hA : AuxPolynomialModPStatement) (hP : EmbeddingProductNonvanishingStatement) : computableWeightedCurveHeightBound :=
  ⟨gramBoundConstant B importedBlockSize hCompatR2, hE B importedBlockSize hCompatR2 modelInst hRangeAux2 cc, bounds_of_block_size hB hO hF hA hP⟩

end ArithmeticCore.D
