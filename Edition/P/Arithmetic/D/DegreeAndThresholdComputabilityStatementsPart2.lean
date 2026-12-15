/- Reading edition
Defines conditional computability statements for the required degree, height threshold,
imported block size, imported constant size, and binary factorization bound.
-/

import P.Arithmetic.C.ComputableIterationAndTowerBounds
import P.Arithmetic.U.UniformHeightBoundsFromRuleExposurePart2
import P.Arithmetic.N.NumberFieldCoordinateReductionDataPart2
import P.Arithmetic.I.IntegerVanishingAndConstraintSpacesPart2
import P.Arithmetic.A.AbcHeightStatementsAndReductionsPart2

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore.HeightElimination

def requiredDegreeComputability : Prop :=
  NatPowPrimrec → ComputableNatArithmetic → ∀ (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ), Computable estimates_of_tangent_lift → Computable kf →
    Computable₂ fun d t => requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) (estimates_of_tangent_lift (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t))

def heightThresholdComputability : Prop :=
  NatPowPrimrec → ComputableNatArithmetic → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => auxiliaryBound4 cF d t (J d t) (Q d t)

def ImportedBlockSizeComputabilityReduction : Prop := NatPowPrimrec → ComputableNatArithmetic → Computable importedBlockSize

def importedConstantSizeComputability : Prop := NatPowPrimrec → ComputableNatArithmetic → Computable ConstantTuple2.importedConstantSizeC

def factorizationBoundComputability : Prop := NatPowPrimrec → ComputableNatArithmetic → Computable₂ ArithmeticCore.F.auxParamThreshold

end ArithmeticCore.E.AdmissibleBounds
