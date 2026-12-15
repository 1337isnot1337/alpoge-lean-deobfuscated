/- Reading edition
States that whenever theta functions transform under a level-congruence symplectic matrix
with linear map A and factor h, then h(0)² det A = 1.
-/

module
public import P.AbelianHeights.T.ThetaJacobianDescentCriteria
public import P.AbelianHeights.C.CongruenceThetaTransformationAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

def thetaMultiplierDetIdentity : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      IsCongruentToIdentity M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, thetaSeries M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaSeries M τ z c) →
            h 0 ^ 2 * A.det = 1

end ArithmeticCore.AbelianHeights2
