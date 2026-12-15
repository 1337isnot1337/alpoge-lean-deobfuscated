/- Reading edition
States that holomorphic functions on open subsets of ℂⁿ are strictly differentiable, and
that local sections of an abelian variety separate nonzero tangent directions under a
normalized uniformization. Together these imply the invertible-derivative property.
-/

module
public import P.AbelianHeights.C.ComplexAffineChartDimensionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry Filter Topology

def holomorphicHasStrictFDeriv : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) (z : Fin n → ℂ), IsOpen V → z ∈ V →
    DifferentiableOn ℂ f V → HasStrictFDerivAt f (fderiv ℂ f z) z

def sectionsSeparateTangents : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M z)).left ⁻¹ᵁ W) →
      ∀ v : Fin A.dim → ℂ, v ≠ 0 → ∃ s : Γ(A.toOver.left, W),
        fderiv ℂ (fun z =>
          AbelianVariety2.sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W s) z₀ v ≠ 0

def invertibleDerivativeOfInputs : Prop :=
  holomorphicHasStrictFDeriv → sectionsSeparateTangents → localSectionsInvertibleDerivative

end ArithmeticCore.AbelianHeights2
