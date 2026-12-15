/- Reading edition
Defines a doubled split at one half, fractional dyadic layers capped at one, and binary
layers recording completed thresholds.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IntegralDifferentialLift

open ZetaTheory.WeightedStepFiberCompatibility

variable {σ : Type}

def splitHalfWeights (P : σ → WeightSystem) : σ ⊕ σ → WeightSystem :=
  Sum.elim (scaleWeights2 2 (cappedWeights (1 / 2) P)) (scaleWeights2 2 (excessWeights (1 / 2) P))

def dyadicLayers (h₀ : ℕ) (P : σ → WeightSystem) : σ × Fin (2 ^ h₀) → WeightSystem := fun x j k =>
  min 1 ((2 : ℝ≥0) ^ h₀ * P x.1 j k - (x.2 : ℕ))

def binaryDyadicLayers (h₀ : ℕ) (P : σ → WeightSystem) : σ × Fin (2 ^ h₀) → WeightSystem := fun x j k =>
  if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P x.1 j k then 1 else 0

end ZetaTheory.SieveParams.IntegralDifferentialLift
