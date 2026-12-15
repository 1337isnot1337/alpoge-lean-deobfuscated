/- Reading edition
Defines the set of primes coprime to the modulus lying in the trivial ray norm class, and
the set of coprime primes arising as relative norms of maximal ideals upstairs.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormClassQuotientMonoid

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def trivialRayClassPrimes : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ rayNormRelation K M m v.asIdeal ⊤}

def normPrimesCoprime : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = v.asIdeal}

end ResidueRing

end RayNormReciprocity

end Deduction2
