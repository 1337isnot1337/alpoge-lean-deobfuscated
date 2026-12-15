/- Reading edition
Defines explicit tower-type constants for field counting and generator reduction, and
states that the counting bounds hold with these constants and that composite constants are
dominated by them.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.F.FieldGenerationCountingHypotheses

section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity _root_.StatementData ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 CountingFieldsBounds2.FieldCountReductions

def fiveExponentialsConstant2 (d g : ℕ) : ℕ := expTower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials2 : Prop := UnramifiedOutsideWith2 fiveExponentialsConstant2 ∧
  DiscriminantMultiplicityWith2 fiveExponentialsConstant2 ∧ NearlyLinearWith2 fiveExponentialsConstant2 ∧ MalleUpperWith2 fiveExponentialsConstant2 ∧
      ClassGroupTorsionWith2 fun d l g => fiveExponentialsConstant2 ((d + 1) * l) g

def reductionConstant (n c g : ℕ) : ℕ := expTower 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def ParameterizedMinimalCountReduction : Prop :=
  MinimalPolynomialCoefficientBound → LinearFormDerivativeControl → MinimalPolynomialRigidity → RigidIntegerPointCount →
      FieldCountReductions.BoundedGeneratorCount reductionConstant

def FiveExponentialComparisons : Prop := (∀ d g, supportCountConstant (FieldCountReductions.recursiveCountingConstant FieldCountReductions.generatorHeightExponent
    reductionConstant) d g ≤
  fiveExponentialsConstant2 d g) ∧ ∀ d l g, localPowerCountConstant fiveExponentialsConstant2 d l g ≤ fiveExponentialsConstant2 ((d + 1) * l) g

end ArithBounds.CountingFieldsBounds2.TowerConstants2
