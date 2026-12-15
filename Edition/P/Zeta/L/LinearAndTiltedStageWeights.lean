/- Reading edition
Defines linear stage weights growing with remaining depth, tilted stage weights modulated
by a centered parameter, and the integer value of a projective-line point over ZMod p.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

def linearStageWeights (r : ℕ) (b c : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ

def tiltedStageWeights (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : ProfileFamily r :=
  fun i j μ => c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b j μ

def onePointToInt {p : ℕ} : OnePoint (ZMod p) → ℤ := fun v => OnePoint.elim v 0 fun k => ((k.val : ℕ) : ℤ)

end ZetaTheory.GridApproximation
