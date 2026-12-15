/- Reading edition
Defines lattice points on a circle, exponential sums, additive energy and Lᵖ moment
bounds, and states uniform moment bounds for Laplace eigenfunctions on flat tori.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticResults.TorusEigenfunctions
open Real Finset

def IsOnLatticeCircle (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ (ω₁ ω₂ c : ℂ) (R : ℝ), LinearIndependent ℝ ![ω₁, ω₂] ∧ ∀ ξ ∈ S, ‖ξ.1 * ω₁ + ξ.2 * ω₂ - c‖ = R

def weightedAdditiveEnergy (l : ℕ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin l => S, ∑ y ∈ Fintype.piFinset fun _ : Fin l => S with ∑ i, x i = ∑ i, y i,
    (∏ i, b (x i)) * ∏ i, b (y i)

def expSum (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ ξ ∈ S, a ξ * Complex.exp (2 * π * Complex.I * (ξ.1 * x + ξ.2 * y))

def torusMoment (p : ℝ) (f : ℝ → ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖f x y‖ ^ p

def HasEnergyBound (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (S : Finset (ℤ × ℤ)), IsOnLatticeCircle S → ∀ b : ℤ × ℤ → ℝ,
  (∀ ξ, 0 ≤ b ξ) → weightedAdditiveEnergy l S b ≤ K l * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def HasExpSumMomentBound (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ S : Finset (ℤ × ℤ), IsOnLatticeCircle S →
  ∀ a : ℤ × ℤ → ℂ, torusMoment p (expSum S a) ≤ K l * (∑ ξ ∈ S, ‖a ξ‖ ^ 2) ^ (p / 2)

open Laplacian in
def HasEigenfunctionMomentBound (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ ω₁ ω₂ : ℂ,
  LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
    (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
      torusMoment p (fun x y => F (x * ω₁ + y * ω₂)) ≤ K l * torusMoment 2 (fun x y => F (x * ω₁ + y * ω₂)) ^ (p / 2)

end ArithmeticResults.TorusEigenfunctions
