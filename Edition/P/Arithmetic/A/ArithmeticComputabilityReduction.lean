/- Reading edition
Defines a conditional computability statement for a specified function assuming primitive
recursive exponentiation and closure of computable functions under arithmetic operations.
-/

import P.Arithmetic.C.ComputableArithmeticClosure
import P.Arithmetic.E.ExplicitNumberFieldReductionFactors
import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces
import P.Arithmetic.A.AbcHeightStatementsSubset

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore.HeightElimination

def ImportedBlockSizeComputabilityReduction : Prop := NatPowPrimrec → ComputableNatArithmetic → Computable importedBlockSize

end ArithmeticCore.E.AdmissibleBounds
