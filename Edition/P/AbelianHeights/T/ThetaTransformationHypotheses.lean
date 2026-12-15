/- Reading edition
Defines propositions about congruence levels of symplectic matrices, existence of points
with trivial stabilizer, differentiability of theta functions and affine changes of
variables rescaling theta vectors by quadratic exponentials.
-/

module
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

def levelGroupCongruence : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → IsCongruentToIdentity (M * N) γ → sourceSiegel τ →
        ProjectivelyEqualThetaConstants M τ (siegelAction γ τ) → IsProjectiveThetaStabilizer M γ

def levelCongruenceOfInputs : Prop :=
  ThetaCongruencePhaseLaw → ThetaClassNonvanishing → levelGroupCongruence

def existsTrivialStabilizerPoint : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      siegelAction γ τ = τ → γ = 1 ∨ γ = -1

def identityActsTrivially : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), siegelAction 1 τ = τ

def thetaFunctionDifferentiable : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M), sourceSiegel τ →
    Differentiable ℂ fun z => thetaSeries M τ z c

def quasiperiodicUnitIsExpQuadratic : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → sourceSiegel τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • periodVector2 τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def thetaAffineTransformRule : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → sourceSiegel τ →
    sourceSiegel τ' → (∀ z, ProjectivelyEqualThetaVectors N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        thetaVector N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • thetaVector N τ z

def thetaAffineRuleOfInputs : Prop :=
  thetaFunctionDifferentiable → ThetaNonvanishing2 → ThetaProjectiveSeparation → ThetaTranslationFormula →
    quasiperiodicUnitIsExpQuadratic → thetaAffineTransformRule

def assemblyOfThetaAffineRule : Prop :=
  ThetaTranslationFormula → ThetaNonvanishing2 → thetaAffineTransformRule → SymplecticCongruenceOfAffineLift

end ArithmeticCore.AbelianHeights2
