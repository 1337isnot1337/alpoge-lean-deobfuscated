/- Reading edition
Assemble arithmetic consequences for elliptic multiples, primitive divisors, sparse
digits and square classes. Square sequence rigidity gives definability of multiplication.
Bounded height counts give a Lehmer estimate used in the Fermat exponent bounds.
-/

module
public import P.Consequences.A.AbcConsequencesForEllipticCurves
public import P.Consequences.T.ThreeConditionalPointCountReductions
public import P.Consequences.P.ParameterBoundsAndSquareSequenceTransfer
public import P.Consequences.H.HeightGapAndAuxiliaryConstantBounds
public import P.Consequences.S.SquarefreeValuesAndSquareClasses
public import P.Consequences.I.IntegralPointHeightCorollary
public import P.Consequences.R.RationalCubicHeightBoundTransfer
public import P.Consequences.S.SIntegralPointCountCorollary
public import P.Consequences.C.CubicRadicalBoundsForRationalPoints
public import P.Consequences.E.ExplicitIndexBoundFromCurveHeights
public import P.Consequences.C.ComputabilityOfThreeDerivedBounds
public import P.Consequences.S.SparseDigitExpansionRadicalBounds
public import P.Consequences.S.SparseDigitPowerExponentFromRadical
public import P.Consequences.R.RadicalBoundsViaPrimorials
public import P.Consequences.C.ComputabilityOfFurtherConstants
public import P.Consequences.C.ConsecutiveSquareSequenceEncoding
public import P.Consequences.M.MultiplicationFromSquareSequences
public import P.Consequences.E.ExplicitBoundedHeightCounting
public import P.Consequences.N.NinthConstantComputability
public import P.Consequences.H.HeightGapFromCountingPowers
public import P.Consequences.F.FermatEquationExponentHeightBound
public import P.Consequences.R.ReductionToFourGeneratedNumberField
public import P.Consequences.H.HeightBoundViaGeneratedSubfield
public import P.Consequences.C.ComputabilityOfExponentBounds
public import P.Consequences.S.SquarefreePolynomialValueLowerBound
public import P.Consequences.S.SquarefreeValueRepresentativeCount

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem index_bound_of_sixth_bound : IntegralMultipleBoundOfAbc :=
  bound_of_point_count_and_aux dup_map_lower_bound canonical_naive_height_diff_bound
    duplication_det_upper_bound_of_inputs height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound
    height_bound_of_local_estimates card_le_of_naive_height_le small_multiple_bound_of_heights
    canonical_height_lower_bound_assembly integral_point_bound_corollary

theorem s_index_bound_of_superelliptic_height : SIntegralMultipleBoundOfAbc :=
  bound_of_point_count_and_set_two dup_map_lower_bound canonical_naive_height_diff_bound
    duplication_det_upper_bound_of_inputs height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound
    height_bound_of_local_estimates card_le_of_naive_height_le small_multiple_bound_of_heights
    canonical_height_lower_bound_assembly
    rat_point_bound_of_cubic_bound s_integral_point_bound

theorem primitive_prime_of_cubic_radical : PrimitiveDivisorOfAbc :=
  bound_of_point_count_and_radical dup_map_lower_bound canonical_naive_height_diff_bound
    duplication_det_upper_bound_of_inputs height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound
    height_bound_of_local_estimates card_le_of_naive_height_le small_multiple_bound_of_heights
    canonical_height_lower_bound_assembly
    point_bound_of_cubic_radical_bound explicit_index_bound_of_heights

theorem index_bound_of_abc_and_sixth_bound (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : IntegralPointHeightBound c) :
    IntegralMultipleIndexBound (integralMultipleConstant (szpiroConstant K 1) c) :=
  index_bound_of_sixth_bound _ c (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK)) hc

theorem s_index_bound_of_abc_and_cubic_height (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (c : ℕ) (hc : SuperellipticHeightBoundAt 1 3 {2} c) :
    SIntegralMultipleBound (sIntegralMultipleConstant (szpiroConstant K 1) c) :=
  s_index_bound_of_superelliptic_height _ c (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK)) hc

theorem primitive_prime_of_abc_and_radical (K : ℕ → ℕ)
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) (E : ℕ) (hE : CubicFormRadicalBound E) :
    PrimitiveDivisorThreshold (primitiveDivisorConstant (szpiroConstant K 1) E) :=
  primitive_prime_of_cubic_radical _ E
    (radical_power_at_one_fiftieth _ (corollary_of_independent_input K hK)) hE

theorem sparse_digit_family_of_radical_bounds : SumBoundsImplySparseDigitRadical :=
  specialize_parameter_bound sparse_digit_bound_of_radical_family

theorem sparse_digit_bound_of_radical_inputs : SumBoundsImplySparseDigitPower :=
  parameter_bound_of_first_implication sparse_digit_bound_of_radical_family sparse_digit_power_of_radical

theorem sparse_digit_corollary_of_radicals : SumBoundsImplySparseDigitPrime :=
  parameter_bound_of_second_implication sparse_digit_bound_of_radical_family
    prime_factor_bound_of_radical_bound

theorem product_definable_of_square_sequence_rigidity : RigidImpliesProductDefinable :=
  multiplication_of_square_threshold square_characterization_of_rigidity
    multiplication_of_square_sequences

theorem lehmer_bound_of_bounded_height_count : LehmerBoundHolds :=
  height_gap_of_specialized_count bounded_height_cardinality_bound height_gap_of_counting_bound

theorem fermat_bound_of_height_estimates : GeneralizedFermatFromBounds :=
  height_gap_consequence_with_aux_bound bounded_height_cardinality_bound height_gap_of_counting_bound
    fermat_exponent_bound_of_estimates bound_of_four_generated_subfield

theorem fermat_corollary_of_height_estimates : FermatExponentFromBounds :=
  height_gap_consequence_of_aux_data bounded_height_cardinality_bound height_gap_of_counting_bound
    fermat_exponent_bound_of_estimates bound_of_generated_subfield_bound

theorem square_class_bound_of_density_inputs : EstimatesToSquareClassCount :=
  square_class_count_of_estimates squarefree_count_of_interval_bounds
    square_class_count_of_two_free_count

end ArithmeticResults
