/- Reading edition
Defines unit-height slices of a weight profile and the count of indices whose slice is
full on an exponential window. The mass of a slice family is the sum over indices of the
slice integral over an exponential interval, divided by the left endpoint.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def slice (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))

open Classical in
def fullSliceCount (s : ℕ → ℝ → ℝ≥0) (h η : ℝ) (m : ℕ) : ℤ → ℕ := fun k' =>
  ((Finset.range m).filter fun j =>
    ∀ μ : ℝ, h * Real.exp (k' * η) < μ → μ ≤ h * Real.exp ((k' + 1) * η) → s j μ = 1).card

def integratedMass (s : ℕ → ℝ → ℝ≥0) (h β₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∫ μ in Set.Ioc h (h * Real.exp β₀), (s j μ : ℝ) / h

end ZetaTheory.GridApproximation
