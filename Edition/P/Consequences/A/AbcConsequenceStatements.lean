/- Reading edition
Defines propositions stating that a polynomial abc bound plus a canonical height lower
bound yields primitive prime divisors, and that integrality of denominators plus abc
yields a denominator height bound.
-/

module
public import P.Consequences.E.EllipticIntegralityAndPrimitiveDivisors
public import P.Consequences.A.AbcSquarefreePolynomialValues

@[expose] public section

namespace ArithmeticResults

open StatementData SquarefreeValues

def abcImpliesPrimitiveDivisors : Prop := polynomialAbcBound → CanonicalHeightLowerBound2 → UniformPrimitiveDivisorExists

def abcImpliesDenominatorBound : Prop := DenominatorIsSquare → polynomialAbcBound → RadicalDenominatorHeightBound

end ArithmeticResults
