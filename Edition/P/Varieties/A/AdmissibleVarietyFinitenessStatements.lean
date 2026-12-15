/- Reading edition
Defines local rings at valuations, equality of local rings between coordinate systems,
derivation generation bounds and an admissible class of smooth projective ideals, then
states finiteness and model implication propositions about them.
-/

import P.Varieties.S.SmoothReductionFinitenessStatements
import P.Varieties.M.ModelFinitenessCaseStatements

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2.EffectiveCase2 ProjectiveVarieties2.BirationalCase2 ProjectiveVarieties2.FieldCase2

namespace ProjectiveVarieties2.GeneralTypeCase2

variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def Local2 (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g / x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}

def SameModel2 (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → Local2 K x O = Local2 K x' O

def HasRegularDerivationBound (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i, GT.Regular2 D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ Local2 K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)

variable {K}

def AreModelEquivalent (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x x' : Fin N → R), IsHomogeneousGenericPoint I x ∧ IsHomogeneousGenericPoint J x' ∧ SameModel2 K x x'

def ImportedIsCanonicallyPolarised (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCase2.ImportedIsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint I x →
      ∃ (r : ℕ) (ψ : Fin r → R), HasRegularDerivationBound K n x ψ ∧ SameModel2 K x ψ

def ImportedIsMinimalSurface (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := ImportedIsGeneral 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint I x → ∃ (r : ℕ) (ψ : Fin r → R), HasRegularDerivationBound K 2 x ψ

def ImportedIsRigid (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ImportedIsCanonicallyPolarised n d I ∨ n = 2 ∧ ImportedIsMinimalSurface d I

def Count2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (G (N + d + finrank ℚ K) * discriminantBound5 S) ∧
      ∀ I, ImportedIsRigid n d I → GoodOutside2 n S I → ∃ J ∈ T, AreModelEquivalent I J

def FinitelyManyUpToEquivalence : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, ImportedIsRigid n d I →
    (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → SmoothCase2.HasSmoothModelAt n O I) → ∃ J ∈ s, AreModelEquivalent I J

def ModelImpliesDerivationGenerated : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K)),
  0 < a → 0 < b → importedIsModel n d a b I → ImportedIsCanonicallyPolarised n d I

end ProjectiveVarieties2.GeneralTypeCase2
