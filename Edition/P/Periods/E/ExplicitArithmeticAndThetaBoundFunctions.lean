/- Reading edition
Defines explicit numerical bounds for torsion, fixed classes, theta heights, projective
presentations and lattice comparisons using factorials, finite sums and iteration.
-/

import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.NumberTheory.NumberField.Basic
import P.ExplicitBounds.E.ExplicitArithmeticBoundFunctions

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open NumberField Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

def boundedIntegerLists (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (PrimitiveRecursiveBounds.integersInSymmetricInterval b).map (· :: l))^[k] [[]]

end PeriodLatticeRealization

end

section
open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

def quadraticFactorialBound (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def fixedClassDegreeFactorial (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def iteratedDegreeCutoff (e : ℕ → ℕ) (n r : ℕ) : ℕ := IteratedDegreeBounds.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def dimensionGrowthFactor (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end PeriodLatticeRealization

end

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Module

def fixedClassDimensionBound (g k N d : ℕ) : ℕ :=
  2 * d * (N ^ (2 * g)) ^ d + relationDegree2 g (2 * k * (d * N ^ 2)) + g

def separationFactorialArgument (e : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1) + n * n) * (d * N ^ 2)

def fixedClassHeightExponent (g d n c s : ℕ) : ℕ :=
  d * ((dimensionGrowthFactor n * d + 1) * (c + (g + 1) * (3 * d * quadraticFactorialBound d)) +
  dimensionGrowthFactor n * ((4 ^ g + 1) * d + d * quadraticFactorialBound d + 1) + s) +
    ((4 ^ g + 1) * d + d * quadraticFactorialBound d)

end PeriodLatticeRealization

end

namespace PeriodLatticeRealization

open Finset BoundedFourierSystems

def thetaLogHeightComparisonBound (g N : ℕ) : ℕ := logHeightComparisonConstant (combinedSystemBound (combinedDimensionLevelBound g N) 8 (4 * (g + 1)) (4 ^ g))

def auxiliaryLogBound (t : ℕ) : ℕ := relationDegree2 t (2 * (t * t)) ^ 2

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
  (2 * 3 ^ fixedClassHeightExponent g d n (thetaLogHeightComparisonBound g N) (∑ m ∈ range (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1)),
    C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def exists_uniform_bound2 (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (auxiliaryLogBound (G + x.1 + uniformSeparationMultiple e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (uniformFixedClassBound e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionBound2 (g d : ℕ) : ℕ :=
  let G := 8 * g * levelEightFactorialBound (g + d)
  ((exists_uniform_bound2 e C G)^[G + 1] (1, 1)).2

end PeriodLatticeRealization

section
open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def twiceFactorialPeriodBound (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * projectionBoundConstant g 2).factorial

end PeriodLatticeRealization

end

section
open ArithBounds.EffectiveBounds
namespace PeriodLatticeRealization

open BoundedFourierSystems

def compositum_generation_estimate (e : ℕ → ℕ) (g : ℕ) : ℕ := scaledDegreeFactorial e g * twiceFactorialPeriodBound g

end PeriodLatticeRealization

end

section
open ArithBounds ArithBounds.CoordinateBoundParameters ArithBounds.FieldOfDefinitionBounds
namespace PeriodLatticeRealization

open Matrix Module NumberField

def levelThirtyTwoDegreeBound (n : ℕ) : ℕ :=
  (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

end PeriodLatticeRealization

end

section
open ArithBounds
namespace PeriodLatticeRealization

open NumberField IntermediateField Finset

def aggregateLevelHeightBound (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := FieldOfDefinitionBounds.extensionDegreeBound (levelThirtyTwoDegreeBound b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1),
    C g d)

def uniformLevelHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  aggregateLevelHeightBound (compositum_generation_estimate e) fun g => parameterizedHeightSumBound e C g (compositum_generation_estimate e g)

end PeriodLatticeRealization

end

section
open ArithBounds ArithBounds.CoordinateBoundParameters ArithBounds.FieldOfDefinitionBounds
namespace PeriodLatticeRealization

open NumberField Module Real

def degreeDiscriminantBound (n : ℕ) : ℕ :=
  FieldOfDefinitionBounds.extensionDegreeBound n + FieldOfDefinitionBounds.discrExponentBound (FieldOfDefinitionBounds.extensionDegreeBound n)

end PeriodLatticeRealization

end

namespace ExplicitArithmeticBounds

open RealInnerProductSpace Module Matrix

def factorialPowerFactorial (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def towerBound5 (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def primitiveRepBound (t : ℕ) : ℕ := 2 * towerBound5 t * (towerBound5 t).factorial

def combinedBound (t : ℕ) : ℕ :=
  t.factorial * (primitiveRepBound t * (t * (factorialPowerFactorial t * (primitiveRepBound t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end ExplicitArithmeticBounds

namespace ExplicitArithmeticBounds

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {t c : ℕ}

def combinedBoundWithExtraFactor (t : ℕ) : ℕ := t.factorial *
  (primitiveRepBound t * (t * (factorialPowerFactorial t * t * (primitiveRepBound t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end ExplicitArithmeticBounds

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix Module NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

def thetaHeightPigeonholeBound (g M H : ℕ) : ℕ :=
  ((boundedIntegerLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

end PeriodLatticeRealization

end

namespace PeriodLatticeRealization

open Matrix ExplicitArithmeticBounds Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

def squaredProductBound (t : ℕ) : ℕ :=
  t * t * (factorialPowerFactorial (t * t) * t.factorial * primitiveRepBound (t * t)) ^ 2 + t

end PeriodLatticeRealization

section
open ArithBounds ArithBounds.EffectiveBounds ArithBounds.FieldOfDefinitionBounds
namespace PeriodLatticeRealization

open NumberField Module
open scoped IntermediateField

def uniformChartDegreeBound (n : ℕ) : ℕ := (2 ^ n).factorial * n

def factorialExponentialBound (n : ℕ) : ℕ := uniformChartDegreeBound n + (n.factorial ^ ((uniformChartDegreeBound n ^ uniformChartDegreeBound n + 1) *
  (2 * (uniformChartDegreeBound n ^ uniformChartDegreeBound n) ^ 2)) * 2 ^ uniformChartDegreeBound n + 2) ^ uniformChartDegreeBound n

end PeriodLatticeRealization

end

section
open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

def power_sum_membership_of_lifts (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

end PeriodLatticeRealization

end

section
open ArithBounds
namespace PeriodLatticeRealization

open Module

def presentationTorsionLevel (b k : ℕ) : ℕ := 16 * k * relationDegree2 b (16 * k) * k

def expTower8 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ relationDegree2 b (16 * k)) ^ 2 *
    (power_sum_membership_of_lifts B (relationDegree2 b (16 * k) * power_sum_membership_of_lifts B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + relationDegree2 b (16 * k) + power_sum_membership_of_lifts B B * n + n

end PeriodLatticeRealization

end

namespace EndomorphismBounds

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def traceGenerationBound (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end EndomorphismBounds

section
open ArithBounds ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters ArithBounds.FieldOfDefinitionBounds
namespace PeriodLatticeRealization

section
open Matrix Module NumberField

def degreeTowerHeightBound (b n : ℕ) : ℕ :=
  levelThirtyTwoDegreeBound b + n + 3 ^ (FieldOfDefinitionBounds.discrExponentBound (levelThirtyTwoDegreeBound b) * (n * n.factorial + n + 1))

end

end PeriodLatticeRealization

end

section
open ArithBounds
namespace PeriodLatticeRealization.AckermannUniformBounds

open NumberField ExplicitArithmeticBounds EndomorphismBounds

def logNumeratorSupport (H : ℕ) : ℕ :=
  ((boundedIntegerLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def heightSupportEncodingBound (b n E : ℕ) : ℕ :=
  let Y := FieldOfDefinitionBounds.discrExponentBound E * (degreeTowerHeightBound b n * (degreeTowerHeightBound b n).factorial + degreeTowerHeightBound b n +
    1)
  traceGenerationBound ((logNumeratorSupport (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def sumOfFactorialBounds (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (combinedBound (t * t)).factorial * (combinedBound (t * t)).factorial

def equivariantPolarizationBound (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * primitiveRepBound (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

def combinedFactorialProductBound (t : ℕ) : ℕ := (combinedBoundWithExtraFactor (equivariantPolarizationBound t)).factorial * t.factorial * t.factorial

def levelSixteenFactorialBound (t : ℕ) : ℕ := combinedFactorialProductBound (t + (16 ^ t) ^ t * 16)

def dimensionAdjustedFactorialBound (b S : ℕ) : ℕ := levelSixteenFactorialBound (sumOfFactorialBounds (S + 16 * b) + 2 * b)

def curve_point_count_final_bound (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def adjustedCurvePointCountBound (t : ℕ) : ℕ := curve_point_count_final_bound (squaredProductBound t) + t * t

def cutoffAt (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def exponentialCutoffBound (n : ℕ) : ℕ := 3 ^ (cutoffAt (n + 8) + n)

def discriminantPointCountBound (b S k : ℕ) : ℕ :=
  exponentialCutoffBound (degreeDiscriminantBound (b + 8 + k.factorial) + S +
    (9 * b + (adjustedCurvePointCountBound (S + 16 * b + k)).factorial))

def presentationInputBound (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (FieldOfDefinitionBounds.discrExponentBound D * (n * n.factorial + n + 1)) + (FieldOfDefinitionBounds.extensionDegreeBound
    (b + t) +
    3 ^ (FieldOfDefinitionBounds.discrExponentBound (FieldOfDefinitionBounds.extensionDegreeBound (b + t)) * (n * n.factorial + n + 1))) +
      (discriminantPointCountBound b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + cutoffAt B

def presentationCoefficientBound (b n S : ℕ) : ℕ :=
  let k := (dimensionAdjustedFactorialBound b S).factorial
  let B := presentationInputBound b n S (presentationTorsionLevel b k)
  let D := expTower8 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def thetaPigeonholeSumBound (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := degreeDiscriminantBound (b + 8 * twiceFactorialPeriodBound g + k.factorial) + discriminantPointCountBound b S k +
    (g + g + 1 + 8 * twiceFactorialPeriodBound g)
  thetaHeightPigeonholeBound g (8 * twiceFactorialPeriodBound g) (3 ^ (cutoffAt Y + Y)) * 2 ^ k.factorial ^ (g + g)

def supportPowerCountBound (n : ℕ) : ℕ := logNumeratorSupport (factorialExponentialBound n) * n ^ logNumeratorSupport (factorialExponentialBound n)

def combinedEncodingCountBound (b n S : ℕ) : ℕ :=
  thetaPigeonholeSumBound b S (dimensionAdjustedFactorialBound b S) * supportPowerCountBound (3 ^ (2 * b * (2 * b)) + n + 3)

end PeriodLatticeRealization.AckermannUniformBounds

end

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters ArithBounds.FieldOfDefinitionBounds
namespace PeriodLatticeRealization

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

def discriminantWeightedHeightSum (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  degreeDiscriminantBound n + degreeDiscriminantBound n * ((List.range (degreeDiscriminantBound n + 1)).map
    (specializedHeightSumBound e C g)).sum

def pairedDimensionHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  discriminantWeightedHeightSum e C (8 * x.1) (x.1 + scaledDegreeFactorial e (8 * x.1) + x.2.1) +
    discriminantWeightedHeightSum e C x.1 (x.1 + scaledDegreeFactorial e x.1 + x.2.1 + x.2.2)

end PeriodLatticeRealization

end

namespace IntegralMatrixReduction

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def shortVectorValueBound (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def formComparisonBound (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end IntegralMatrixReduction

section
open ArithBounds.EffectiveBounds
namespace IntegralMatrixReduction

open Matrix

def shortBasisValueBound (t : ℕ) : ℕ := t * t * (t + shortVectorValueBound t)

def transitionEntryBound (t : ℕ) : ℕ :=
  formComparisonBound t ((1 + t ^ 2 + (2 + formComparisonBound t (2 * t * (t + shortVectorValueBound t)))) *
    shortBasisValueBound t)

def transitionProductEntryBound (t : ℕ) : ℕ := (t * transitionEntryBound t + 1) ^ (2 * transitionEntryBound t + 1) ^ (t * (t * t))

def centralizerComparisonBound (t : ℕ) : ℕ :=
  formComparisonBound t (shortBasisValueBound t + t * t * (transitionProductEntryBound t * transitionProductEntryBound t * shortBasisValueBound t))

end IntegralMatrixReduction

end

namespace ExplicitArithmeticBounds

open RealInnerProductSpace Module

def latticeComparisonBound (t : ℕ) : ℕ := IntegralMatrixReduction.centralizerComparisonBound (t + (t * primitiveRepBound t) ^ 2)

end ExplicitArithmeticBounds

section
open ArithBounds.EffectiveBounds
namespace PeriodLatticeRealization

open Matrix ExplicitArithmeticBounds RealInnerProductSpace

def inverseScale2 (t : ℕ) : ℕ :=
  t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * primitiveRepBound (t * t))

def formComparisonBound2 (t : ℕ) : ℕ := latticeComparisonBound (inverseScale2 t) * t

end PeriodLatticeRealization

end

namespace PeriodLatticeRealization

open Matrix

def equivariantFormComparisonBound (t : ℕ) : ℕ := formComparisonBound2 (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

end PeriodLatticeRealization

section
open ArithBounds.EffectiveBounds
namespace PeriodLatticeRealization

open Matrix


def polarizationComparisonConst (t : ℕ) : ℕ :=
  equivariantFormComparisonBound t + t.factorial * (t.factorial * equivariantFormComparisonBound t + 1) ^ t

end PeriodLatticeRealization

end

namespace PeriodLatticeRealization

variable {β D S : ℕ → ℕ}

namespace AckermannUniformBounds

def adjustedEquivariantComparisonBound (b S k : ℕ) : ℕ := polarizationComparisonConst (sumOfFactorialBounds (S + 16 * b) + k + 2 * b)

end AckermannUniformBounds

end PeriodLatticeRealization
