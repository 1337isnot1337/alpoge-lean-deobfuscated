/- Reading edition
Defines a von Mangoldt-type sum over primes dividing N, the corresponding finite Euler
correction product, and a function recovering s(s−1) times Dedekind zeta from a completed
one with its difference quotient at zero.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeMangoldtAndCompletedZeta

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

open scoped Classical in
noncomputable def badPrimeVonMangoldt (N : ℕ) (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if (N : 𝓞 K) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal ^ k = n then
      Real.log (Ideal.absNorm v.asIdeal) else 0

open scoped Classical in
noncomputable def badEulerFactor (N : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if (N : 𝓞 K) ∈ v.asIdeal then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1

noncomputable def zetaFromCompleted (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ChebyshevBounds.dedekindZetaWitness hFE K s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

noncomputable def zetaFromCompletedSlope (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  dslope (zetaFromCompleted hFE K) 0

end PairBounds2

end Deduction2
