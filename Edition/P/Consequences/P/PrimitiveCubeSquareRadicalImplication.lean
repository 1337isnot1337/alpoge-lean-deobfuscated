/- Reading edition
Defines the assertion that primitive cube–square abc estimates with constants C imply the
radical power bound at ε = 1/50 with constant C(1).
-/

module
public import P.Consequences.S.SzpiroHallHeightConjectureForms

@[expose] public section

namespace ArithmeticResults

def PrimitiveRadicalBoundOfCubeSquareAbc : Prop :=
  ∀ C : ℕ → ℕ, PrimitiveCubeSquareAbc C → PrimitiveRadicalPowerBound (1 / 50) (C 1)

end ArithmeticResults
