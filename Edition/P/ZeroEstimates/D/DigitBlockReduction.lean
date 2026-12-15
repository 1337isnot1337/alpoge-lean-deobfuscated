/- Reading edition
Defines the random variable obtained from a modular variable by dividing its integer
representative by a scale Ω and reducing modulo v, extracting one block of digits.
-/

module
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

def digitQuotient {q : ℕ} (Ω v : ℕ) (X : SampleDomain → ZMod q) : SampleDomain → ZMod v := fun ω => (((X ω).val / Ω : ℕ) : ZMod v)

end ZeroEstimates
