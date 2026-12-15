/- Reading edition
Defines the linear ramp table (r − i)·ω + c, the affine ramp table built from slopes δ and
σ on a window indicator, and the integral bound used for fibre interpolation estimates.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells

def hLimitLeft (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j => (r - (i : ℕ)) • ω j + c j

def bound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), ((ZeroEstimates.Cone.scaledNormalizedWeight N ω j μ : ℝ) * rho2 r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂logMeasure p

def affineRampTable (r : ℕ) (U : Set ℝ) (δ σ : ℝ≥0) : ProfileFamily r :=
  fun i => ZeroEstimates.Cone.prefixProfile 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • indicatorWeight U)

end ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
