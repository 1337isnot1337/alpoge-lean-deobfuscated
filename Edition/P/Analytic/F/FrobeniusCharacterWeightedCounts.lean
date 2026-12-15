/- Reading edition
Selects Hecke characters realizing Galois characters and defines conjugate-weighted
coefficient sums, logarithmically weighted Frobenius prime powers and exact-norm prime
counts.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def realizingHeckeCharacter (hr : galoisCharacterRealization) (ψ : Gal(L/K) →* ℂˣ) : HeckeCharacter K :=
  (hr K L ψ).choose

variable (K L) in
def galoisCharacters : Finset (Gal(L/K) →* ℂˣ) :=
  (Set.finite_univ : (Set.univ : Set (Gal(L/K) →* ℂˣ)).Finite).toFinset

def characterWeightedCoeff (hr : galoisCharacterRealization) (σ : Gal(L/K)) (n : ℕ) : ℂ :=
  ∑ ψ ∈ galoisCharacters K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (realizingHeckeCharacter hr ψ).twistedMangoldt n

open scoped Classical in
def frobeniusPrimePowerWeight (σ : Gal(L/K)) (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ frobeniusPrimes τ then
      Real.log (Ideal.absNorm v.asIdeal) else 0

def frobeniusPrimeCountAtNorm (σ : Gal(L/K)) (n : ℕ) : ℕ :=
  {v ∈ frobeniusPrimes σ | Ideal.absNorm v.asIdeal = n}.ncard

end

end Chebotarev
end Deduction2
