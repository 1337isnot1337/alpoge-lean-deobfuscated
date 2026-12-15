/- Reading edition
Defines weighted theta sums over shifted lattices and residue classes, quantitative Siegel
reduction conditions and products of theta constants selected by characteristic
congruences.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def thetaExpTerm (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def multisetMonomial (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def weightedShiftedThetaSum (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, multisetMonomial s (fun j => n j + a j) * thetaExpTerm τ z fun j => n j + a j

def weightedCosetThetaSum (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, multisetMonomial s (fun j => u j + M * k j) * thetaExpTerm τ z fun j => u j + M * k j

def weightedThetaSeries2 (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) : ℂ :=
  weightedShiftedThetaSum s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def imaginaryTrace2 (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def IsReducedSiegel (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  sourceSiegel τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def MatchesHalfLevelResidue {M : ℕ} (c : ThetaCharacteristic g M) (s : ThetaCharacteristic g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def IsThetaResidueSelector {M : ℕ} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) : Prop :=
  ∀ s, MatchesHalfLevelResidue (σ s) s

def selectedThetaConstantProduct (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) : ℂ :=
  ∏ s, thetaConstant M τ (σ s)

end ArithmeticCore.AbelianHeights2
