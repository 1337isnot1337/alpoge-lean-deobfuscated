/- Reading edition
Defines the fractional linear matrix action, congruence and projective theta stabilizer
conditions, the coordinate ring of scaled theta constants, and products indexed by
characteristic lifts.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial

variable {g : ℕ}

def siegelDenominator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def siegelAction (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (siegelDenominator γ τ)⁻¹

def IsCongruentToIdentity {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def ProjectivelyEqualThetaConstants (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ thetaConstant M τ' = κ • thetaConstant M τ

def IsProjectiveThetaStabilizer (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, sourceSiegel σ → ProjectivelyEqualThetaConstants M σ (siegelAction γ σ)

variable (g) in
def scaledThetaEvaluation (M : ℕ) :
    MvPolynomial (ThetaCharacteristic g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} → ℂ) :=
  aeval fun c p => p.1 * thetaConstant M p.2.1 c

variable (g) in
def thetaKernelIdeal (M : ℕ) : Ideal (MvPolynomial (ThetaCharacteristic g M) ℂ) :=
  RingHom.ker (scaledThetaEvaluation g M)

variable (g) in
abbrev thetaConeCoordinateRing (M : ℕ) := MvPolynomial (ThetaCharacteristic g M) ℂ ⧸ thetaKernelIdeal g M

def levelFourCharacteristicIndex (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    ThetaCharacteristic g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def IsParitySection
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def paritySectionMonomial (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (ThetaCharacteristic g M) ℂ :=
  ∏ v, X (levelFourCharacteristicIndex M (s v))

end ArithmeticCore.AbelianHeights2
