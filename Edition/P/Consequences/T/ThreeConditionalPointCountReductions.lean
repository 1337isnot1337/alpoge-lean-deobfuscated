/- Reading edition
Combines common height and point-counting estimates with three different sets of auxiliary
hypotheses to derive corresponding conditional bounds with explicit constants.
-/

module
public import P.Consequences.E.EllipticDivisibilityExplicitStatements
public import P.Consequences.E.EllipticPointEstimateAssembly
public import P.Consequences.R.RationalCubicPointDenominators
public import P.Consequences.E.EllipticDenominatorPrimeDivisibility
public import P.Consequences.P.PrimeDenominatorClosureUnderAddition
public import P.Consequences.P.PrimeFactorReciprocalAndCountBounds

@[expose] public section

namespace ArithmeticResults

theorem bound_of_point_count_and_aux (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hL : LargeHeightStep) (torsionCard : BoundedHeightPointCount) (auxBound16 : UniformLowerBoundStep)
    (hE : CombinedLowerBoundStep)
    (hI : IntegralMultipleOfHeightBounds) : IntegralMultipleBoundOfAbc := fun K c hK hc ↦
  hI c (heightDenominator K) canonicalHeight_properties (derive_auxiliary_point_estimate hA hComparison13)
    (point_bound_of_height_count hA hComparison13 hU hP hS hL torsionCard auxBound16 hE K hK) hc

theorem bound_of_point_count_and_set_two (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hL : LargeHeightStep) (torsionCard : BoundedHeightPointCount) (auxBound16 : UniformLowerBoundStep)
    (hE : CombinedLowerBoundStep)
    (hR : SIntegralHeightOfSuperelliptic) (hI : SIntegralMultipleOfHeightBounds) :
    SIntegralMultipleBoundOfAbc := fun K c hK hc ↦
  hI c (heightDenominator K) canonicalHeight_properties (derive_auxiliary_point_estimate hA hComparison13) (hR c hc)
    (point_bound_of_height_count hA hComparison13 hU hP hS hL torsionCard auxBound16 hE K hK)

theorem bound_of_point_count_and_radical (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hL : LargeHeightStep) (torsionCard : BoundedHeightPointCount) (auxBound16 : UniformLowerBoundStep)
    (hE : CombinedLowerBoundStep)
    (hR : RadicalBoundOfCubicForm) (hI : PrimitiveDivisorOfHeightBounds) :
    PrimitiveDivisorOfAbc := fun K E hK hM ↦
  hI (heightDenominator K) E canonicalHeight_properties (derive_auxiliary_point_estimate hA hComparison13)
    (hR E rational_cubic_point_denominators hM)
    (denominator_bound_of_sum_and_square prime_dvd_den_neg_and_add rational_cubic_point_denominators) prime_factor_sum_and_card_bounds
    (point_bound_of_height_count hA hComparison13 hU hP hS hL torsionCard auxBound16 hE K hK)

end ArithmeticResults
