/- Reading edition
States that function-field-independent sections on an affine open have linearly
independent value functions along a scaled uniformization over any open set, and records
the implication it supports.
-/

module
public import P.AbelianHeights.A.AbelianFunctionsAsThetaRatios

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry

def sectionValueIndependence : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W →
    ∀ (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (∀ z ∈ V, ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M z)).left ⁻¹ᵁ W) →
    ∀ (n : ℕ) (c : Fin n → ℂ) (s : Fin n → Γ(A.toOver.left, W)),
      LinearIndependent F (fun k => (A.toOver.left.germToFunctionField W).hom (s k)) →
      (∀ z ∈ V, ∑ k, c k *
        AbelianVariety2.sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W (s k) = 0) →
      ∀ k, c k = 0

def sectionIndependenceImplication : Prop :=
  sectionValueIndependence → independentFunctionsForceZeroCoeffs

end ArithmeticCore.AbelianHeights2
