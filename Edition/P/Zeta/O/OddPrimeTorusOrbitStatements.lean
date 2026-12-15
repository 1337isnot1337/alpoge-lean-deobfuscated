/- Reading edition
Defines two propositions asserting that certain orbit-level properties hold for every
torus orbit structure over every odd prime.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction

def OddPrimeWordCongruenceEstimate : Prop := ForOddPrimeTorusOrbits fun X => WordCongruenceEstimate X

def OddPrimeWordCauchyEstimate : Prop := ForOddPrimeTorusOrbits fun X => WordCauchyEstimate X

end ZetaTheory.WittFrameConstruction.WittCoordinates2
