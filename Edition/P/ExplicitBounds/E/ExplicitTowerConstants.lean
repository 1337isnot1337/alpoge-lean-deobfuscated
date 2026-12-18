/- Reading edition
This module only defines constants and propositions; it proves no bound.
`fiveLevelFieldCountConstant` is the five-level exponential tower used for field counts,
and `generatorCountThreshold` is the four-level tower used as the generator threshold.
`FiveLevelFieldAndTorsionBounds` conjoins the unramified-outside, discriminant
multiplicity, nearly linear, and Malle field-count bounds at
`fiveLevelFieldCountConstant` with the class-group torsion bound at the shifted degree
`(d + 1) * l`. `ParameterizedMinimalCountReduction` is the implication from
`MinimalPolynomialCoefficientBound`, `LinearFormDerivativeControl`,
`MinimalPolynomialRigidity`, and `RigidIntegerPointCount` to `BoundedGeneratorCount` at
`generatorCountThreshold`. `FiveExponentialComparisons` conjoins the two stated
comparisons bounding `supportCountConstant` and `powerClassCountConstant` by
`fiveLevelFieldCountConstant`, the second at the shifted degree.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.F.FieldGenerationCountingHypotheses

section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity _root_.StatementData
    ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 CountingFieldsBounds2.FieldCountReductions

def fiveLevelFieldCountConstant (d g : ℕ) : ℕ := expTower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def FiveLevelFieldAndTorsionBounds : Prop := FieldsUnramifiedOutsideBound fiveLevelFieldCountConstant ∧
  DiscriminantMultiplicityBound fiveLevelFieldCountConstant ∧ NearlyLinearFieldCountBound fiveLevelFieldCountConstant ∧
      MalleFieldCountBound fiveLevelFieldCountConstant ∧
      ClassGroupTorsionBound fun d l g => fiveLevelFieldCountConstant ((d + 1) * l) g

def generatorCountThreshold (n c g : ℕ) : ℕ := expTower 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def ParameterizedMinimalCountReduction : Prop :=
  MinimalPolynomialCoefficientBound → LinearFormDerivativeControl → MinimalPolynomialRigidity → RigidIntegerPointCount →
      FieldCountReductions.BoundedGeneratorCount generatorCountThreshold

def FiveExponentialComparisons : Prop := (∀ d g, supportCountConstant (FieldCountReductions.recursiveCountingConstant
    FieldCountReductions.generatorHeightExponent
    generatorCountThreshold) d g ≤
  fiveLevelFieldCountConstant d g) ∧ ∀ d l g, powerClassCountConstant fiveLevelFieldCountConstant d l g ≤
      fiveLevelFieldCountConstant ((d + 1) * l) g

end ArithBounds.CountingFieldsBounds2.TowerConstants2
