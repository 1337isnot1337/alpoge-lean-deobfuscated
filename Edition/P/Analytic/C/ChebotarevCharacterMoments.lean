/- Reading edition
Defines a moment sum over realizing Hecke characters weighted by conjugated Galois
character values at σ, and the set of base primes all of whose primes above have
nontrivial inertia.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.F.FrobeniusCharacterWeightedCounts

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def frobeniusMomentSum (hr : galoisCharacterRealization) (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) : ℂ :=
  ∑ ψ ∈ galoisCharacters K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (realizingHeckeCharacter hr ψ).toFun v.asIdeal ^ k

variable (K L) in
def fullyRamifiedPrimes : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥}

end

end Chebotarev
end Deduction2
