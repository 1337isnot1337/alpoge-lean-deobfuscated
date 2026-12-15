/- Reading edition
Defines generic points of homogeneous ideals, a good reduction general type class,
birational equivalence over an extension, and Szpiro type and finiteness propositions over
a field or its algebraic closure.
-/

import P.Varieties.F.FinitenessConditionsForSmoothModels
import P.AdditionalResults.G.GeneralTypeForDynamicalModuli

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2.EffectiveCase2 ProjectiveVarieties2.SmoothCase2

namespace ProjectiveVarieties2.BirationalCase2

variable {N : ℕ} {K : Type} [Field K]

def IsHomogeneousGenericPoint (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def IsAdmissibleVariety (n d : ℕ) [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ImportedIsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint I x → GT.GeneralType2 K R) ∧
      ∀ v ∉ S, HasSmoothModelAt n (v.valuation K).valuationSubring I

def Birational2 (L : Type) [Field L] [Algebra K L] (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra L R) (x x' : Fin N → R), IsHomogeneousGenericPoint (I.map (map (algebraMap K L))) x ∧
    IsHomogeneousGenericPoint (J.map (map (algebraMap K L))) x'

def Szpiro2 : Prop := ∀ N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)), IsAdmissibleVariety n d S I →
    ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
      (t : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) L), finrank ℚ L ≤ c ∧
      IsHomogeneousGenericPoint (I.map (map (algebraMap K L))) x ∧ IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧
      aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, Height.logHeight₁ (χ.coeff α) ≤ c * discriminantBound5 S

def FinitenessOverClosure : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsAdmissibleVariety n d S I → ∃ J ∈ T, Birational2 (AlgebraicClosure K) I J

def EquivalentFormFiniteness : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsAdmissibleVariety n d S I → ∃ J ∈ T, Birational2 K I J

end ProjectiveVarieties2.BirationalCase2
