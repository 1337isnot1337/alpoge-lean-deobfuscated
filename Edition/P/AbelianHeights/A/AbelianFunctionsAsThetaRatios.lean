/- Reading edition
Defines propositions about analytic uniformizations of abelian varieties: open hitting,
local representation of function field elements, uniqueness, linear independence transfer
and quotient representations, chained into functions being theta ratios.
-/

module
public import P.AbelianHeights.T.ThetaFunctionsOnAbelianVarieties

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry MvPolynomial

def uniformizationHitsOpens : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens), Nonempty W → ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ z ∈ V₀, ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M z)).left ⁻¹ᵁ W

def localRepresentationExists : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (f : A.functionField2) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.representsLocallyOn (A.scaledMatrixUniformization u N M) f h V

def hitsOpensImpliesLocalRepr : Prop := uniformizationHitsOpens → localRepresentationExists

def localRepresentationUnique : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (f f' : A.functionField2) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.representsLocallyOn (A.scaledMatrixUniformization u N M) f h V → A.representsLocallyOn (A.scaledMatrixUniformization u N M) f' h V →
      f = f'

def hitsOpensImpliesReprUnique : Prop := uniformizationHitsOpens → localRepresentationUnique

def independentCoeffsForceZeroFunctions : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField2) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def independentFunctionsForceZeroCoeffs : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField2) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty → LinearIndependent F f →
      (∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, c k = 0

def coeffVanishImpliesFunctionVanish : Prop :=
  independentFunctionsForceZeroCoeffs → independentCoeffsForceZeroFunctions

def periodicQuotientIsThetaRatio : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)) * H z =
        G z * H (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ))) →
    ∃ (P Q : MvPolynomial (ThetaCharacteristic g M) ℂ) (e : ℕ), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧
      (∃ z, eval (fun c => thetaSeries M Ω z c) Q ≠ 0) ∧
      ∀ z, G z * eval (fun c => thetaSeries M Ω z c) Q = H z * eval (fun c => thetaSeries M Ω z c) P

def localEntireQuotientRepr : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (f : A.functionField2) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (G H h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧
        Differentiable ℂ G ∧ Differentiable ℂ H ∧ IsOpen V ∧ V.Nonempty ∧
        A.representsLocallyOn (A.scaledMatrixUniformization u N M) f h V ∧ (∀ z ∈ V, H z ≠ 0 ∧ h z = G z / H z) ∧
        ∀ v, u (N.mulVec v) = 0 → ∀ z, G (z + (M : ℂ) • v) * H z = G z * H (z + (M : ℂ) • v)

def sectionEntireQuotientRepr : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ f : A.functionField2, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W))
      (G H : (Fin A.dim → ℂ) → ℂ),
      (A.toOver.left.germToFunctionField W).hom s = f ∧ Differentiable ℂ G ∧ Differentiable ℂ H ∧
      (∃ z, H z ≠ 0) ∧
      ∀ z, ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M z)).left ⁻¹ᵁ W →
        H z * AbelianVariety2.sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W s = G z

def hitsOpensAndSectionsGiveQuotient : Prop :=
  uniformizationHitsOpens → sectionEntireQuotientRepr → localEntireQuotientRepr

def reductionToThetaRatios : Prop :=
  thetaDifferentiableLine → periodicQuotientIsThetaRatio → localEntireQuotientRepr →
    FunctionsAreThetaRatios

end ArithmeticCore.AbelianHeights2
