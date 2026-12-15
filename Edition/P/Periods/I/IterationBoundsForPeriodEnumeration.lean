/- Reading edition
Establishes explicit iteration bounds for curve point counts, theta pigeonhole estimates,
encoding counts, and presentation coefficients by combining bounds for their constituent
functions.
-/

import P.Periods.I.IterationBoundsForFixedClassHeights

namespace PeriodLatticeRealization.Closed2

open FieldOfDefinitionBounds HeightConstants Independence4 WeilHeight

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [IterateBound H s x i] [IterateBound H s y j]
  [IterateBound H s z k] [IterateBound H s u l] [IterateBound H s v m] [IterateBound H s w n] [BoundedEstimate H fun _ => e] [BoundedEstimate H E] [BoundedBy H C]

instance : IterateBound H s (twiceFactorialPeriodBound x) (i + 16) := .hTransport2 x fun _ => by
  unfold twiceFactorialPeriodBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.heightBound15 x) (i + 8) := .hTransport2 x fun _ => by
  unfold Witnesses.heightBound15
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.thetaLocusComplexityBound x) (i + 13) := .hTransport2 x fun _ => by
  unfold Witnesses.thetaLocusComplexityBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.powerTowerBound x) (i + 6) := .hTransport2 x fun _ => by
  unfold Witnesses.powerTowerBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (factorialPowerFactorial x) (i + 6) := .hTransport2 x fun _ => by
  unfold factorialPowerFactorial
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (shortBasisBound x) (i + 7) := .hTransport2 x fun _ => by
  unfold shortBasisBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (approximationBound x) (i + 9) := .hTransport2 x fun _ => by
  unfold approximationBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (squaredProductBound x) (i + 14) := .hTransport2 x fun _ => by
  unfold squaredProductBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.adjustedCurvePointCountBound x) (i + 21) := .hTransport2 x fun _ => by
  unfold Witnesses.adjustedCurvePointCountBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.compositeThetaBound x y z) (max i (max j k) + 42) := .lift₃ x y z fun _ => by
  unfold Witnesses.compositeThetaBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (thetaHeightPigeonholeBound x y z) (max i (max j k) + 10) := .lift₃ x y z fun _ => by
  unfold thetaHeightPigeonholeBound
  rw [sum_lengths_bounded_integer_lists]
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.thetaPigeonholeSumBound x y z) (max i (max j k) + 66) := .lift₃ x y z fun _ => by
  unfold Witnesses.thetaPigeonholeSumBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (combinedBoundWithExtraFactor x) (i + 17) := .hTransport2 x fun _ => by
  unfold combinedBoundWithExtraFactor
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.factorialBound3 x) (i + 13) := .hTransport2 x fun _ => by
  unfold Witnesses.factorialBound3
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.combinedFactorialProductBound x) (i + 33) := .hTransport2 x fun _ => by
  unfold Witnesses.combinedFactorialProductBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.levelSixteenFactorialBound x) (i + 39) := .hTransport2 x fun _ => by
  unfold Witnesses.levelSixteenFactorialBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (finalCoordinateBound x) (i + 17) := .hTransport2 x fun _ => by
  unfold finalCoordinateBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.sumOfFactorialBounds x) (i + 21) := .hTransport2 x fun _ => by
  unfold Witnesses.sumOfFactorialBounds
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.dimensionAdjustedFactorialBound x y) (max i j + 65) := .lift₂ x y fun _ => by
  unfold Witnesses.dimensionAdjustedFactorialBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.boundedListsTotalLength x) (i + 9) := .hTransport2 x fun _ => by
  unfold Witnesses.boundedListsTotalLength
  rw [sum_lengths_bounded_integer_lists]
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (PeriodLatticeRealization.boundedListsTotalLength x) (i + 9) := .hTransport2 x fun _ => by
  unfold PeriodLatticeRealization.boundedListsTotalLength
  rw [sum_lengths_bounded_integer_lists]
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (galoisDegreeBound x) (i + 5) := .hTransport2 x fun _ => by
  unfold galoisDegreeBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (factorialExponentialBound x) (i + 14) := .hTransport2 x fun _ => by
  unfold factorialExponentialBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.supportPowerCountBound x) (i + 25) := .hTransport2 x fun _ => by
  unfold Witnesses.supportPowerCountBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.combinedEncodingCountBound x y z) (max i (max j k) + 132) := .lift₃ x y z fun _ => by
  unfold Witnesses.combinedEncodingCountBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (levelThirtyTwoDegreeBound x) (i + 8) := .hTransport2 x fun _ => by
  unfold levelThirtyTwoDegreeBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (torsionLevelBound x y) (max i j + 18) := .lift₂ x y fun _ => by
  unfold torsionLevelBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (traceGenerationBound x) (i + 9) := .hTransport2 x fun _ => by
  unfold traceGenerationBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.searchBound x y z) (max i (max j k) + 49) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold Witnesses.searchBound
  extract_lets Y'
  have : IterateBound H t Y' _ := inferInstance
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (finalBound5 e x) (i + 35) := .hTransport2 x fun _ => by
  unfold finalBound5
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (uniformLevelHeightBound e C x) (i + 93) := .hTransport2 x fun t => by
  intro _
  unfold uniformLevelHeightBound aggregateLevelHeightBound
  extract_lets D'
  have : IterateBound H t D' _ := inferInstance
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (AbelianVarietyEnumeration.enumerationBound e C x y) (max i j + 275) := .lift₂ x y fun _ => by
  unfold AbelianVarietyEnumeration.enumerationBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (nestedBound3 x y) (max i j + 4) := .lift₂ x y fun _ => by
  unfold nestedBound3
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (degreeHeightBound2 x y z u) (max i (max j (max k l)) + 21) := .lift_four x y z u fun _ => by
  unfold degreeHeightBound2
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.enumerationBound2 x y z u) (max i (max j (max k l)) + 53) := .lift_four x y z u fun t => by
  intro _ _ _ _
  unfold Witnesses.enumerationBound2
  extract_lets D' B'
  have : IterateBound H t D' _ := inferInstance
  have : IterateBound H t B' _ := inferInstance
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (presentationTorsionLevel x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold presentationTorsionLevel
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.projectivePresentationBound x y z) (max i (max j k) + 151) := .lift₃ x y z fun _ => by
  unfold Witnesses.projectivePresentationBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (Witnesses.presentationCoefficientBound x y z) (max i (max j k) + 161) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold Witnesses.presentationCoefficientBound
  extract_lets k' B' D' H'
  have : IterateBound H t k' _ := inferInstance
  have : IterateBound H t B' _ := inferInstance
  have : IterateBound H t D' _ := inferInstance
  have : IterateBound H t H' _ := inferInstance
  exact .mono35 inferInstance (by decide)

end PeriodLatticeRealization.Closed2
