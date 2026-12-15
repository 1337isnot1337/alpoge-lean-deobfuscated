/- Reading edition
Defines the coordinate map sending a residue-valued random variable to the residue class
of its natural representative divided by a fixed integer.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

def digitQuotient {q : ℕ} (Ω v : ℕ) (X : SampleDomain → ZMod q) : SampleDomain → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end ZeroEstimates
