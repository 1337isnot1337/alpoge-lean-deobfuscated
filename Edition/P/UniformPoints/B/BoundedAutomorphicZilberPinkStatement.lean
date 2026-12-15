/- Reading edition
Bundles uniform vanishing for varieties containing a regular subfield, bounded covers by
nondegenerate pieces, ordered regularity levels and a bounded homogeneous relation into
one target statement.
-/

import P.UniformPoints.Q.QuantitativeUniformityStatements

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Coordinates4 GT
open UniformBounds2.GeneralPosition2 (CutOutInWeight2 points2)

def IsRightInvertible {k : Type} [Field k] {N : ℕ} (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ W ≤ adjoin k (Set.range ξ) ∧ W ≠ ⊥ ∧ recursiveStep σ k W
def UniformForSubfield : Prop := Uniformly2 fun σ B K X => IsRightInvertible σ X → PointsInBoundedHypersurface B K X
def UniformComponentCover : Prop := Uniformly2 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 B Z ∧ ¬ IsRightInvertible σ Z
def UniformRecursiveStep : Prop := ∀ n : ℕ, ∃ σ, ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], Algebra.trdeg k K ≤ n → GeneralType2 k K → recursiveStep σ k K
def BoundedHomogeneousRelation : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ σ, ∀ n ∈ Set.Icc 1 σ, ∀ m ∈ Set.Icc 1 σ, ∀ (K R : Type) [Field K] [NumberField K] [Field R] [Algebra K R]
  (z : Fin n → R) (D : Fin n → Derivation K R R) (r : ℕ) (ψ : Fin r → R), Module.finrank ℚ K ≤ σ → UniformBounds2.FinitenessOverClosure K R →
  IsTranscendenceBasis K z → (Matrix.of fun i j => D i (z j)) = 1 →
  (∀ᶠ j : ℕ in Filter.atTop, Module.rank K (Submodule.span K {g | Regular2 D j g}) ≤ σ * j ^ n) →
  Submodule.span K (Set.range ψ) = {g | Regular2 D m g} → adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤ →
    ∃ B ≤ G σ, ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous B ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0

def AllUniformBounds2 : Prop := UniformForSubfield ∧ UniformComponentCover ∧ UniformRecursiveStep ∧ BoundedHomogeneousRelation
end UniformPoints2
