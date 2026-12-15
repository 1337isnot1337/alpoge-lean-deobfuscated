/- Reading edition
Defines two implications deriving combined bounds from radical divisibility and a Tamagawa
divisor bound, and secondary bounds from divisibility in both directions.
-/

module
public import P.Consequences.T.TamagawaConductorStatements

@[expose] public section

namespace ArithmeticResults

def CombinedBoundsOfRadicalAndTamagawa : Prop := RadicalDividesConductor → TamagawaDivisorBound → AbcCurveSizeBounds

def SecondaryBoundsOfMutualDivisibility : Prop := RadicalDividesConductor → ConductorDividesRadical → ModularParametrizationBound

end ArithmeticResults
