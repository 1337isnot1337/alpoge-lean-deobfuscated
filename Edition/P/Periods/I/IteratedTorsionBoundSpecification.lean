/- Reading edition
Defines an explicit torsion bound by iterating a pair of growth estimates and states its
required validity under weighted tangent height bounds.
-/

import P.Periods.R.RootsOfUnityHeightRescaling
import P.Periods.S.SeparatedThetaFixedClassBounds

namespace PeriodLatticeRealization

open Finset HeightConstants

def thetaLogHeightComparisonBound (g N : ℕ) : ℕ := logHeightComparisonConstant (combinedSystemBound (combinedDimensionLevelBound g N) 8 (4 * (g + 1)) (4 ^ g))

def relationSquareBound (t : ℕ) : ℕ := relationDegree2 t (2 * (t * t)) ^ 2

def levelEightFactorialBound (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def uniformSeparationMultiple (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * reductionConstant g
  let d := fixedClassDegreeFactorial g k N
  separationFactorialArgument e N d (fixedClassDimensionBound g k N d)).factorial

def uniformFixedClassBound (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * reductionConstant g
  let d := fixedClassDegreeFactorial g k N
  let n := fixedClassDimensionBound g k N d
  (2 * 3 ^ fixedClassHeightExponent g d n (thetaLogHeightComparisonBound g N) (∑ m ∈ range (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1)), C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def boundStep (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (relationSquareBound (G + x.1 + uniformSeparationMultiple e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (uniformFixedClassBound e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionDimBound (g d : ℕ) : ℕ :=
  let G := 8 * g * levelEightFactorialBound (g + d)
  ((boundStep e C G)^[G + 1] (1, 1)).2

def TorsionBoundOfWeightedTangentHeights : Prop :=
  ∀ e C, HeightFunctions.EliminationBound e C → ∀ g d, TorsionCardinalityBound g d (torsionDimBound e C g d)

end PeriodLatticeRealization
