/- Reading edition
Defines an effective counting estimate for abelian Galois extensions and a least-prime
bound requiring prime norm coprime to the absolute discriminant of the extension field.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements

namespace Deduction2

open NumberField IsDedekindDomain

noncomputable section

def abelianChebotarevCountingBound (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ (σ : Gal(L/K)) (x : ℝ), 2 ≤ x →
    |(primeIdealCount (frobeniusPrimes σ) x : ℝ) - conjugacyClassDensity σ * logarithmicIntegral x| ≤
      C * conjugacyClassDensity σ * √x * (logAbsDiscriminant L + Module.finrank ℚ L * Real.log x)

def abelianLeastFrobeniusPrimeBound (C : ℝ) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    (∀ a b : Gal(L/K), a * b = b * a) → ∀ σ : Gal(L/K), 1 < Module.finrank ℚ L →
    ∃ v ∈ frobeniusPrimes σ, (Ideal.absNorm v.asIdeal).Prime ∧
      ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ discr L) ∧
      (Ideal.absNorm v.asIdeal : ℝ) ≤ C * logAbsDiscriminant L ^ 2

end

end Deduction2
