/- Reading edition
Defines uniform statements for points on varieties of bounded complexity over finitely
generated fields, covering vanishing polynomials of bounded degree, smooth hypersurfaces,
covers by nondegenerate subvarieties and point counts.
-/

import P.AdditionalResults.U.UniformGeneralTypePointBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Coordinates4 GT
open UniformBounds2.GeneralPosition2 (CutOutInWeight2 points2)

def recursiveStep (σ : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ m ≤ σ ∧ g ≠ 0 ∧ Regular2 D m g ∧ ∀ i, Regular2 D m (g * z i)
section
variable {k : Type} [Field k] {N : ℕ}
def Dominates2 (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ σ) ∧ b.totalDegree ≤ σ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ recursiveStep σ k W
def PointsInBoundedHypersurface (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points2 K X, eval x P = 0
end
def Uniformly2 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight2 σ X → p σ (G σ) (K : Set k) X

def Uniform3 : Prop := Uniformly2 fun σ B K X => Dominates2 σ X → PointsInBoundedHypersurface B K X
def ProjectiveSmoothnessCondition : Prop := Uniformly2 fun {k _ N} _ B K X => ∀ (F : MvPolynomial (Fin N) k) (δ : ℕ), 3 ≤ N → N < δ → F.IsHomogeneous δ →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → X = {x | eval x F = 0} → PointsInBoundedHypersurface B K X
def PeriodRepresentation : Prop := ∀ μ : ℕ → ℕ, Computable μ → Uniformly2 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred2 X Z ∧ ∃ e ≤ B, CutOutInWeight2 e Z ∧ ¬ Dominates2 (μ e) Z
def Count2 : Prop := Uniformly2 fun {k _ N} σ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → recursiveStep σ k (adjoin k (Set.range ξ))) → (points2 K X).encard ≤ B

def Quantitative2 : Prop := Uniform3 ∧ ProjectiveSmoothnessCondition ∧ PeriodRepresentation ∧ Count2
end UniformPoints2
