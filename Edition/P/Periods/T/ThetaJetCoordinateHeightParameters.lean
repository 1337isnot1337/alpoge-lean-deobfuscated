/- Reading edition
Defines coordinates built from powers of theta values and determinants of translated jets,
together with explicit numerical bounds for their heights.
-/

import P.Periods.T.ThetaReductionAndTransformationCriteria

namespace PeriodLatticeRealization

open Transcendence.K Matrix

def fourPowerFactor (g : ℕ) : ℕ := 4 * 4 ^ g

def coordinateHeightExponent (g : ℕ) : ℕ := (g + 3) * fourPowerFactor g + 1

abbrev ThetaExpressionIndex (g N M : ℕ) : Type :=
  LayeredIndex (Fin g) M ⊕ LayeredIndex (Fin g) M ⊕ (Option (Fin g) → LayeredIndex (Fin g) N) × LayeredIndex (Fin g) M

variable {g : ℕ}

noncomputable def Reduction5.squarefreeMonomialDerivative (γ : Reduction5 (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (j : Option (Fin g)) : ℂ :=
  γ.phase a * jets Ω (γ.map a) j

noncomputable def stageSlot (N M : ℕ) (a : V (Fin g)) (χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M)
    (ρ : V (Fin g) → Option (Fin g) → ℂ) : ThetaExpressionIndex g N M → ℂ
  | .inl b => ρ (point2 b) none ^ coordinateHeightExponent g
  | .inr (.inl b) => (∏ c, ρ (point2 (χ c)) none) ^ 4 * ρ (point2 b) none ^ ((g + 2) * fourPowerFactor g + 1)
  | .inr (.inr (I, b)) =>
    (M ^ g * (of fun i j => ex (sym (point2 (I i)) a) * ρ (a + point2 (I i)) j).det) ^ fourPowerFactor g * ρ (point2 b) none

def CoversQuarterClasses {M : ℕ} (χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M) : Prop :=
  ∀ q : V (Fin g), reducesTo2 4 q 0 → ∃ c, reducesTo2 2 (point2 (χ c)) q

def scaled_trace_direction_bound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def coordinateFactorialTerm (g : ℕ) : ℕ := coordinateHeightExponent g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def coordinateHeightBound (g M R : ℕ) : ℕ := ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ coordinateHeightExponent g

def combinedCoordinateBound (g M R : ℕ) : ℕ := scaled_trace_direction_bound g M + coordinateFactorialTerm g + 2 ^ coordinateHeightExponent g * coordinateHeightBound g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end PeriodLatticeRealization
