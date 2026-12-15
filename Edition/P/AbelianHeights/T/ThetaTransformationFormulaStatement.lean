/- Reading edition
States the theta transformation formula under level congruence symplectic matrices with
continuous automorphy factors and constant characters, and the implication assembling
foundational theta inputs.
-/

module

public import P.AbelianHeights.S.ScaledThetaTopologyHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

def thetaTransformationFormula : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity (M * N) γ →
      ∃ (ε : ThetaCharacteristic g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', ThetaCharacteristicCongruent M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | sourceSiegel τ} ∧
        ContinuousOn h {x | sourceSiegel x.1} ∧
        ∀ τ, sourceSiegel τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, thetaSeries M (siegelAction γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * thetaSeries M τ z c

def thetaFoundationsAssembly : Prop :=
  ThetaTorsionProjectiveInvariance → ThetaImageInclusionFromTorsion → ThetaHolomorphicLift → ThetaLiftConstantPeriodDifferences →
    AffineOfConstantPeriodDifferences → ThetaProjectiveSeparation → SymplecticCongruenceOfAffineLift →
    thetaTransformationFormula → ThetaClassNonvanishing → scaledThetaLocalApproximation

end ArithmeticCore.AbelianHeights2
