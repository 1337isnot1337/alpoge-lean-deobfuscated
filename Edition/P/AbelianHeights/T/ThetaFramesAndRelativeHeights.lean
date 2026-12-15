/- Reading edition
Defines theta series with characteristics, normalized derivatives of theta constants,
frame determinants, proportionality under complex embeddings and logarithmic heights
divided by relative field degree.
-/

module
public import Mathlib

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def sourceSiegel (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev ThetaCharacteristic (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def thetaSeries (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
      2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

def thetaConstant (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) : ℂ :=
  thetaSeries M τ 0 c

abbrev SymmetricIndex (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def symmetricDirection (p : SymmetricIndex g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def normalizedThetaDerivative (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M)
    (p : SymmetricIndex g) : ℂ :=
  deriv (fun t : ℂ => thetaConstant M (τ + t • symmetricDirection p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (SymmetricIndex g) → ThetaCharacteristic g M

def thetaFrameDeterminant (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (SymmetricIndex g) =>
    t.elim (thetaConstant M τ (f s)) fun p => normalizedThetaDerivative M τ (f s) p).det

def thetaFrameExponent (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def isScaledEmbedding {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

def relativeLogHeight3 (L : Type) {L' ι : Type} [Field L] [Field L'] [NumberField L'] [Algebra L L']
    [Finite ι]
    (w : ι → L') : ℝ :=
  logHeight w / finrank L L'

end ArithmeticCore.AbelianHeights2
