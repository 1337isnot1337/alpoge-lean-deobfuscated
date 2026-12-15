/- Reading edition
Defines a homeomorphic parametrization of the half-strip with real part below one and
imaginary part above 3/4 by pairs of reals, and states a Pfaffian-type complexity property
for j.
-/

import Mathlib
import P.AdditionalResults.D.DefinableChartsAndModularIdentities
import P.AdditionalResults.P.PfaffianCountingProofFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

noncomputable section

def coord9 (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def scaledProfile (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def stripParam (t u : ℝ) : ℂ := coord9 t + (3 / 4 + scaledProfile u) * Complex.I
def splitCoords {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := stripParam (x (e₁ n)) (x (e₂ n))

def hProj4 : Prop :=
  (∃ K : PfaffianCounting.SchemeClass 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (PfaffianCounting.hasGraphSizeBound ι), K.ok S L ∧ ∀ n,
        (fun x => (splitCoords e₁ e₂ x n).re) ∈ PfaffianCounting.W L ∧ (fun x => (splitCoords e₁ e₂ x n).im) ∈ PfaffianCounting.W L ∧
        (fun x => (ModularUnlikelyIntersections.jComplex (splitCoords e₁ e₂ x n)).re) ∈ PfaffianCounting.W L ^ 4 ∧
        (fun x => (ModularUnlikelyIntersections.jComplex (splitCoords e₁ e₂ x n)).im) ∈ PfaffianCounting.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => stripParam p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => stripParam p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => stripParam p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end EffectiveZilberPink.K
