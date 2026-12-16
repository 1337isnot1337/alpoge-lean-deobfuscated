/- Reading edition
Defines the arithmetic level witness structure bundling Loc maps X and Y, IsRat and
GoodApprox data for y₁ and y₂, renamings g, jointly Uniform2 residue maps E₁ and E₂
with PrimePowerApproximation along negatedNodeIndex, and the shiftedStep element x.
-/

import P.PrimeCoordinates.I.IntegralNodeEvaluationEstimates
import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
import P.Arithmetic.A.AsymptoticScaleFilterBounds
import P.PrimeCoordinates.R.RationalApproximationHypotheses
import P.PrimeCoordinates.E.ExplicitNodeDegreeAndPrimeBounds
import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scales.ScaleConfig]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
structure _root_.ArithmeticCore.Scales.ArithmeticLevelWitness (d : DegreeTheory A) {s : Sc} (𝒮 :
    ArithmeticCore.Scales.StructuralData A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : SampleDomain → ℤ
  Y : SampleDomain → ℤ
  hLocX : Loc X
  hLocY : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  hRatOne : IsRat d y₁ ((ArithmeticCore.Scales.scaleParam s) + 1) D₁
  hRatTwo : IsRat d y₂ ((ArithmeticCore.Scales.scaleParam s) + 1) D₂
  hApproxFirst : ArithmeticCore.Scales.GoodApprox 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.interpolated j α) X
  lift₂ : ArithmeticCore.Scales.GoodApprox 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → RenamingGroup
  E₁ : ∀ p : PrimeInDyadicInterval C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeInDyadicInterval C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  uniform_coordinate_pair : ∀ p, Uniform2 (pair2 (E₁ p) (E₂ p))
  hat : ∀ p v, PrimePowerApproximation s (linearCombo (E₁ p) (E₂ p) (negatedNodeIndex k v)) (rename2 (g v) X) ∧
      PrimePowerApproximation s (E₂ p) (rename2 (g v) Y)
abbrev _root_.ArithmeticCore.Scales.ArithmeticLevelWitness.x {s : Sc} {𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s}
    {j k α ε₁ ε₂ D₁ D₂} (U : ArithmeticCore.Scales.ArithmeticLevelWitness d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeInDyadicInterval C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := shiftedStep (𝒮 p).T j α (linearCombo (U.E₁ p) (U.E₂ p) (negatedNodeIndex k v)) (U.E₂ p)
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
