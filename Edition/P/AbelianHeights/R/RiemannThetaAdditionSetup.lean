/- Reading edition
Defines the orthogonal four-by-four Hadamard transform matrix, fourfold products of
weighted shifted theta sums, transformed characteristics and arguments, and the phase
weight used in Riemann theta addition identities.
-/

module
public import P.AbelianHeights.W.WeightedThetaSumsAndSiegelReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def riemannHadamardMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

def quadWeightedThetaProduct (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) : ℂ :=
  ∏ i, weightedShiftedThetaSum (S i) τ (a i) (z i)

def riemannTransformedChar (a : Fin 4 → Fin g → ℝ) (α : Fin g → Fin 2) : Fin 4 → Fin g → ℝ :=
  fun i j => ∑ k, riemannHadamardMatrix i k * a k j + ((α j : ℕ) : ℝ) / 2

def riemannTransformedArg (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) : Fin 4 → Fin g → ℂ :=
  fun i j => ∑ k, (riemannHadamardMatrix i k : ℂ) * z k j + ((β j : ℕ) : ℂ) / 2

def riemannPhaseFactor (a : Fin 4 → Fin g → ℝ) (β : Fin g → Fin 2) : ℂ :=
  ((2 : ℂ) ^ g)⁻¹ * exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * a 0 j))

end ArithmeticCore.AbelianHeights2
