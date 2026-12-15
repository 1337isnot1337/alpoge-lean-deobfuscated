/- Reading edition
States that local holomorphic quotients on a dense open set glue to a global quotient,
that function field elements pull back to locally meromorphic functions, and records
reductions between these statements.
-/

module
public import P.AbelianHeights.A.AbelianFunctionsAsThetaRatios

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry

def globalQuotientOfLocalQuotients : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (k : (Fin n → ℂ) → ℂ), IsOpen S → Dense S →
    DifferentiableOn ℂ k S →
    (∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
      DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
      ∀ w ∈ Metric.ball z r ∩ S, b w * k w = a w) →
    ∃ G H : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ Differentiable ℂ H ∧ (∃ z, H z ≠ 0) ∧
      ∀ z ∈ S, H z * k z = G z

def functionFieldLocallyMeromorphic : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ f : A.functionField2, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom s = f ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin A.dim → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
        DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
        ∀ w ∈ Metric.ball z r, ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M w)).left ⁻¹ᵁ W →
          b w * AbelianVariety2.sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M w)).left W s = a w

def localMeromorphicReduction : Prop := uniformizationHitsOpens → functionFieldLocallyMeromorphic

def meromorphicPullbackReduction : Prop :=
  uniformizationHitsOpens → functionFieldLocallyMeromorphic → globalQuotientOfLocalQuotients →
    sectionEntireQuotientRepr

end ArithmeticCore.AbelianHeights2
