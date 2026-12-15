/- Reading edition
Defines propositions asserting computable bounds on field degree, models and heights for
ideals of given type over number fields, plus a reduction-based counting condition.
-/

import P.Varieties.P.ProjectiveFinitenessConjectures

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2.EffectiveCase2 ProjectiveVarieties2.BirationalCase2

namespace ProjectiveVarieties2.MainTheorems

def ComputableFinitenessBound : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), IsAdmissibleVariety n d S I → ∃ (L R : Type) (_ : Field L) (_ : NumberField L)
    (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsHomogeneousGenericPoint (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * discriminantBound5 S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * discriminantBound5 S) ∧
    ∀ I, IsAdmissibleVariety n d S I → ∃ J ∈ T, Birational2 K I J

def ModelImpliesDerivationGenerated : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (I : Ideal (MvPolynomial (Fin N) K)), 0 < a → 0 < b → importedIsModel n d a b I →
    (∀ v ∉ S, GoodReduction2 n d a b (v.valuation K).valuationSubring I) → IsAdmissibleVariety n d S I

end ProjectiveVarieties2.MainTheorems
