/- Reading edition
States uniform vanishing, covering and counting statements for points of bounded varieties
with an explicit Ackermann-type bound replacing an abstract computable function.
-/

import P.AdditionalResults.U.UniformGeneralTypePointBounds

set_option autoImplicit false
namespace UniformPoints2.PointBounds2
open MvPolynomial IntermediateField Coordinates4 GT UniformBounds2.GeneralPosition2 Set
def Uniformly2 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight2 σ X → p (ack 23 (σ + 1)) (K : Set k) X
def Uniform3 : Prop := Uniformly2 fun B K X => (∃ e, Dominates2 e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points2 K X, eval x P = 0
def Lang2 : Prop := Uniformly2 fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 B Z ∧ ∀ e, ¬ Dominates2 e Z
def Count2 : Prop := Uniformly2 fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType2 k (adjoin k (range ξ))) → (points2 K X).encard ≤ B
end UniformPoints2.PointBounds2
