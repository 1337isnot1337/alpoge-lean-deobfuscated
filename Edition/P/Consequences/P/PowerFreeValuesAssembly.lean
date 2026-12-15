/- Reading edition
Combines imported counting, root and density results with a polynomial radical bound to
deduce power-free value statements, positive densities, infinitude results and
short-interval squarefree density.
-/

module
public import P.Consequences.P.PowerFreeDensityAssemblies
public import P.Consequences.L.LocalDensityProductConvergence
public import P.Consequences.P.PowerFreePolynomialResidueBoxCount
public import P.Consequences.P.PeriodicLatticeBoxCounting
public import P.Consequences.B.BoxDensitySieveReduction
public import P.Consequences.S.SeparablePolynomialBezoutDenominators
public import P.Consequences.P.PrimePowerPolynomialRootCount
public import P.Consequences.M.MediumPrimeCountFromResidueRoots
public import P.Consequences.S.ShiftedSetHitDoubleCounting
public import P.Consequences.L.LargeSquareFactorsOfPolynomialValues
public import P.Consequences.L.LargePrimeSquareTailReduction
public import P.Consequences.U.UnivariateBoxDensityTransfer
public import P.Consequences.P.PowerFreeDensityLocalFactors
public import P.Consequences.S.SquarefreeDensityEulerProductPart2
public import P.Consequences.S.ShortIntervalDensityFromBoxDensity
public import P.Consequences.I.InfinitePowerFreeValuesFromDensity
public import P.Consequences.S.SquarefreeIntervalsFromPowerFreeDensity
public import P.Consequences.P.PolynomialRootCountsInIntegerBoxes
public import P.Consequences.E.EliminationOfLeadingVariable
public import P.Consequences.L.LargePrimeDivisibilityInBoxFibres
public import P.Consequences.C.CommonPrimeSieveInductionStep
public import P.Consequences.C.CommonPrimeSieveDimensionInduction
public import P.Consequences.Q.QuadraticValuationOfRootDifference
public import P.Consequences.P.PolynomialPrimeDivisorRootPlace
public import P.Consequences.S.ShiftedValuationHeightBounds
public import P.Consequences.I.IntegerPolynomialRootHeight
public import P.Consequences.D.DiscriminantFromPolynomialHeight
public import P.Consequences.A.ArithmeticInputsForFewLargeSquares
public import P.Consequences.S.ShiftedPolynomialZeroCountingArgument
public import P.Consequences.S.SquarefreeConstantFactorSplit
public import P.Consequences.D.DiscriminantBezoutCoprimality
public import P.Consequences.P.PolynomialBoxCountingReduction
public import P.Consequences.S.SquarefreePolynomialVariableInduction
public import P.Consequences.S.SquarefreeMainImplicationProof

@[expose] public section

namespace ArithmeticResults

theorem powerFree_values_of_radical_bound (h : PolynomialValueRadicalLowerBound) :
    PowerFreeDensityInShortIntervals :=
  short_interval_density_of_radical_bound local_density_product_convergence finite_prime_sieve_density
    periodic_density_estimate box_density_sieve_reduction separable_derivative_bezout_identity root_count_prime_pow_le_of_bezout
    medium_prime_square_sieve_bound shifted_count_bound large_square_bound_of_radical_bound
    large_prime_square_tail_reduction univariate_box_density_transfer short_interval_density_of_box_density h

theorem powerFree_density_pos_iff : PowerFreeDensityPositiveIff :=
  power_free_density_positive_iff_of_bezout separable_derivative_bezout_identity root_count_prime_pow_le_of_bezout
    power_free_density_of_root_bounds

theorem infinite_powerFree_values (h : PolynomialValueRadicalLowerBound) :
    InfinitelyManyPowerFreeValues :=
  infinite_power_free_of_radical_bound (fun h' => powerFree_values_of_radical_bound h')
    powerFree_density_pos_iff infinite_powerFree_of_positive_density h

theorem squarefree_short_interval_density (h : PolynomialValueRadicalLowerBound) :
    SquarefreeDensityInShortIntervals :=
  short_interval_squarefree_of_radical_bound (fun h' => powerFree_values_of_radical_bound h')
    squarefree_density_x_eq_six_div_pi_sq squarefree_intervals_of_power_free h

theorem multivariate_powerFree_values (h : UniformSeparablePolynomialHeightBound) : MultivariablePowerFreeDensity :=
  multivariable_density_of_sharp_height local_density_product_convergence finite_prime_sieve_density
    periodic_density_estimate box_density_sieve_reduction separable_derivative_bezout_identity root_count_prime_pow_le_of_bezout
    medium_prime_square_sieve_bound shifted_count_bound polynomial_root_count_bounds
    exists_elimination_polynomial large_prime_fibre_count_of_box_bound sieve_dimension_step
    sieve_step_implies_all_dimensions valuation_root_sub_int_of_simple_root exists_root_above_prime_dvd_eval
    shifted_product_places_bound root_height_bound_of_coeff_power log_discr_le_of_generator_polynomial
    arithmetic_inputs_imply_few_squares estimate_of_shifted_zero_bounds squarefree_constant_split
    exists_discriminant_bezout_coprime polynomial_box_count_of_aux_bounds squarefree_cases_of_variable_step
    squarefree_main_implication h

end ArithmeticResults
