/- Reading edition
Defines the ring of p-typical Witt vectors with coefficients in a residue-field closure
for a prime p, the base coefficient ring used throughout the frame and orbit
constructions.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import Mathlib.RingTheory.WittVector.Basic

@[expose] public section

namespace ZetaTheory.WittFrameConstruction
open AuxiliaryTheory

abbrev WittRing2 (p : ℕ) [Fact p.Prime] : Type := WittVector p (PrimeCoordinates.PrimeFieldClosure p)

end ZetaTheory.WittFrameConstruction
