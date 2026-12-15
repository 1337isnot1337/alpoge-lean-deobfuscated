/- Reading edition
Defines smooth ideals with tangent frames, good reduction outside a finite set of primes,
smooth general type ideals and several computably bounded finiteness statements for models
and birational classes.
-/

import P.Varieties.E.EffectiveFinitenessStatements

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2.EffectiveCase2 ProjectiveVarieties2.BirationalCase2

namespace ProjectiveVarieties2.FieldCase2

variable {N : ℕ}

def ProjectiveSmoothnessCondition {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent2 I φ x

def GoodOutside2 {K : Type} [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ v ∉ S, ∃ g : GL (Fin N) K, ProjectiveSmoothnessCondition n ((move g I).comap (map (v.valuation K).valuationSubring.subtype))

def FiniteModelClassification (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * discriminantBound5 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated2 (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * discriminantBound5 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), importedIsModel n d a b I → IsLinearlyNormal I → GoodOutside2 n S I →
      ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → FiniteModelClassification a 0 fun N d r => (2 * r) ^ G (N + d + a)

def ComputableModelFiniteness : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → FiniteModelClassification a b fun N d r => G (N + d + a + b + r)

def ImportedIsGeneral {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCase2.ImportedIsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint I x → GT.GeneralType2 K R

def ImportedGeneralCase : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), ImportedIsGeneral n d I → GoodOutside2 n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsHomogeneousGenericPoint (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * discriminantBound5 S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * discriminantBound5 S) ∧
    ∀ I, ImportedIsGeneral n d I → GoodOutside2 n S I → ∃ J ∈ T, Birational2 K I J

end ProjectiveVarieties2.FieldCase2
