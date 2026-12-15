/- Reading edition
Defines weighted theta section terms and sums, complex polynomial evaluation, the grid
bound, a large level cutoff, and the vanishing, grid-to-global and tail bound
propositions.
-/

import P.AbelianHeights.T.ThetaConeIngredientInterfaces
import P.Periods.S.SiegelReductionDefinitions

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.HarmonicSeparation
open MvPolynomial Complex
open scoped Nat

variable {g : ℕ}

def weightedSectionTerm (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  F (fun j => v j + M * k.1 j) (fun j => v' j + M * k.2 j) * thetaExpTerm τ 0 (fun j => v j + M * k.1 j) *
    thetaExpTerm τ 0 (fun j => v' j + M * k.2 j)

def weightedThetaSeries3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ) : ℂ :=
  ∑' k, weightedSectionTerm M τ F v v' k

def polyAtComplexPoint (P : MvPolynomial (Fin g) ℂ) (u u' : Fin g → ℝ) : ℂ :=
  eval (fun j => (u j : ℂ) + I * u' j) P

def WeightedSumVanishes : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ), 0 < M →
  sourceSiegel τ → (∀ c : ThetaCharacteristic g M × ThetaCharacteristic g M, harmonicPairing τ c P = 0) → ∀ a a' : Fin g → Fin M,
    weightedThetaSeries3 M τ (polyAtComplexPoint P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) = 0

def degreePowerBound (d n : ℕ) : ℕ := (n + 1) ^ ((n + 1) * d)

def GridToGlobalBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Q : MvPolynomial ι ℂ) (ε : ℝ),
  Q.totalDegree ≤ n → (∀ j : ι → Fin (n + 1), ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ ≤ ε) →
    ∀ x : ι → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ≤ ε * degreePowerBound (Fintype.card ι) n * (1 + ∑ i, |x i|) ^ (Fintype.card ι * n)

def thetaLevelThreshold4 (g d : ℕ) : ℕ := 2 ^ (4 * (g + d + 4)) * (g + 1)!

def ThetaTailBound : Prop := ∀ (g d M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (B : ℝ)
  (v v' : Fin g → ℝ), PeriodLatticeRealization.IsSiegelReduced3 τ → thetaLevelThreshold4 g d ≤ M → (∀ j, |v j| ≤ 1) → (∀ j, |v' j| ≤ 1) →
    (∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) →
      Summable (weightedSectionTerm M τ F v v') ∧
        ‖∑' k, if k = 0 then 0 else weightedSectionTerm M τ F v v' k‖ ≤ B * Real.exp (-M) * ‖thetaExpTerm τ 0 v * thetaExpTerm τ 0 v'‖

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.HarmonicSeparation
