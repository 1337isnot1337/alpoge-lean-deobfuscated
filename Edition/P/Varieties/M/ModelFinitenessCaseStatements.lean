/- Reading edition
Defines propositions asserting finiteness up to linear change of coordinates for families
of projective ideals with good models, in special, torsion and general cases.
-/

import P.Varieties.P.ProjectiveFinitenessConjectures

noncomputable section

open MvPolynomial ProjectiveVarieties2.SmoothCase2 ProjectiveVarieties2.BirationalCase2

namespace ProjectiveVarieties2.ProjectiveFiniteness

def ControlledApproximation (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, importedIsModel n d a b I →
    IsLinearlyNormal I → (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → HasSmoothModelAt n O I) →
      ∃ g : GL (Fin N) K, move g I ∈ s

def Torsion2 : Prop := ∀ a, 0 < a → ControlledApproximation a 0

def ComputableModelFiniteness : Prop := ∀ a b, 0 < a → 0 < b → ControlledApproximation a b

def IsAdmissibleVariety {N : ℕ} {K : Type} [Field K] (n d : ℕ) (T : Finset K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ImportedIsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsHomogeneousGenericPoint I x → GT.GeneralType2 K R) ∧
      ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → HasSmoothModelAt n O I

def ImportedGeneralCase : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsAdmissibleVariety n d T I → ∃ J ∈ s, Birational2 K I J

end ProjectiveVarieties2.ProjectiveFiniteness
