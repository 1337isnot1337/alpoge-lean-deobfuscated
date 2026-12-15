/- Reading edition
Defines coefficients expressing products of theta functions of levels one and e+1 as
combinations of level e+2 theta functions, states the product formula and its
invertibility, and their combined implication.
-/

module
public import P.AbelianHeights.L.LevelThetaProductDecomposition

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def thetaProductCoeff (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (a b c : Fin g → ℤ) : ℂ :=
  if ∀ j, (M : ℤ) ^ 2 ∣ c j - a j - b j then
    ∑' ℓ : Fin g → ℤ, let t : Fin g → ℂ := fun j =>
        (M : ℂ) * ((((c j - a j - b j) / (M : ℤ) ^ 2 : ℤ) : ℂ) + ((e : ℂ) + 2) * ℓ j) +
          (a j : ℂ) / M - (b j : ℂ) / (((e : ℂ) + 1) * M)
      exp (Real.pi * I * ((e : ℂ) + 1) / ((e : ℂ) + 2) * (t ⬝ᵥ Ω *ᵥ t))
  else 0

def thetaProductFormula : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ (e : ℕ) (a b : Fin g → ℤ) (z : Fin g → ℂ),
      levelThetaSeries M Ω 1 a z * levelThetaSeries M Ω (e + 1) b z =
        ∑ c : Fin g → Fin ((e + 2) * M ^ 2), thetaProductCoeff M Ω e a b (fun j => (c j : ℤ)) *
          levelThetaSeries M Ω (e + 2) (fun j => (c j : ℤ)) z

def thetaProductInvertible : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, sourceSiegel Ω →
    ∀ (e : ℕ) (c : Fin g → Fin ((e + 2) * M ^ 2)),
    ∃ w : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ,
      ∀ c' : Fin g → Fin ((e + 2) * M ^ 2),
        ∑ a, ∑ b, w a b * thetaProductCoeff M Ω e (fun j => (a j : ℤ)) (fun j => (b j : ℤ))
          (fun j => (c' j : ℤ)) = if c' = c then 1 else 0

def thetaProductImplication : Prop :=
  thetaProductFormula → thetaProductInvertible → LevelThetaProductExpansion

end ArithmeticCore.AbelianHeights2
