/- Reading edition
Defines two conditional assertions with a common elliptic arithmetic hypothesis and
distinct conclusions in the corollaries namespace.
-/

module
public import P.Consequences.S.SmallGaloisImageRadicalCriteria
public import P.Consequences.E.EffectiveExceptionalGaloisImageBounds

@[expose] public section

namespace ArithmeticResults

def EllipticArithmeticFirstImplication : Prop := EllipticArithmetic.ExplicitExceptionalJRadicalBound → DenominatorRadicalBoundOfSmallImage

def EllipticArithmeticSecondImplication : Prop := EllipticArithmetic.ExplicitExceptionalJRadicalBound → ExceptionalPrimeDenominatorRadical

end ArithmeticResults
