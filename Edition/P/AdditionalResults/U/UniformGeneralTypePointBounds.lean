/- Reading edition
Defines uniform polynomial separation, covering and counting statements for points over
bounded degree extensions, together with generic constancy of general type in polynomial
families.
-/

import P.AdditionalResults.G.GeneralTypeAndUniformPointBounds

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.GeneralPosition2
open MvPolynomial IntermediateField Coordinates4 GT

section
variable {k : Type} [Field k] {N : ℕ}
def CutOutInWeight2 (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def Dominates2 (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType2 k W
def points2 (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}
end
def Uniformly2 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ d : ℕ), ∃ B, ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d → ∀ X : Set (Fin N → k), CutOutInWeight2 δ X → p δ B (K : Set k) X

def Uniform3 : Prop := Uniformly2 fun δ B K X => Dominates2 δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points2 K X, eval x P = 0
def PeriodRepresentation : Prop := ∀ μ : ℕ → ℕ, Uniformly2 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred2 X Z ∧ ∃ e ≤ B, CutOutInWeight2 e Z ∧ ¬ Dominates2 (μ e) Z
def Count2 : Prop := Uniformly2 fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType2 k (adjoin k (Set.range ξ))) → (points2 K X).encard ≤ B
def GeneralTypeConstructible : Prop := ∀ (ι ν : Type) [Fintype ι] [Fintype ν] (T : Set (MvPolynomial (ι ⊕ ν) ℚ)) (𝔭 : Ideal (MvPolynomial ι ℚ)), 𝔭.IsPrime →
  ∃ s ∉ 𝔭, ∃ g : Prop, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (c : ι → k), (∀ P ∈ 𝔭, aeval c P = 0) → aeval c s ≠ 0 →
    ∀ (L : Type) [Field L] [Algebra k L] (ξ : ν → L), (∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim c x) A = 0) → eval x P = 0) →
      (GeneralType2 k (adjoin k (Set.range ξ)) ↔ g)

def Quantitative2 : Prop := Uniform3 ∧ PeriodRepresentation ∧ Count2

end UniformBounds2.GeneralPosition2
