/- Reading edition
Defines a level-N theta null series with integer characteristic and states that suitable
translated theta values are linearly independent, together with an implication from that
independence to a further statement.
-/

module
public import P.AbelianHeights.T.ThetaAdditionProductFormula

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def levelThetaNull (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℤ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let x : Fin g → ℂ := fun j => ((r j + N * ℓ j : ℤ) : ℂ)
    exp (Real.pi * I / N * (x ⬝ᵥ Ω *ᵥ x))

def thetaTranslateIndependence : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ (e : ℕ) (α : Fin g → Fin (M ^ 2)) (u : (Fin g → Fin (e + 2)) → ℂ),
      (∀ b : Fin g → Fin ((e + 1) * M ^ 2), ∑ k, u k *
        levelThetaNull ((e + 1) * (e + 2) * M ^ 2) Ω (fun j => ((e : ℤ) + 1) *
          ((α j : ℤ) + (M : ℤ) ^ 2 * (k j : ℤ)) - ((e : ℤ) + 2) * (b j : ℤ)) = 0) →
      u = 0

def thetaIndependenceReduction : Prop :=
  thetaTranslateIndependence → thetaProductInvertible

end ArithmeticCore.AbelianHeights2
