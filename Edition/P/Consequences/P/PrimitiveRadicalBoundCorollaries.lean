/- Reading edition
Combines a primitive weighted radical bound with height, duplication, and torsion lemmas
to obtain point counts, scaled torsion statements, integral point counts, and minimal
model consequences.
-/

module
public import P.Consequences.C.ConditionalHeightChainAssemblies
public import P.Consequences.C.CanonicalHeightLowerBoundAssembly
public import P.Consequences.F.FourMultiplesAndSingularReductionPart2
public import P.Consequences.D.DuplicationNaiveHeightEstimate
public import P.Consequences.C.CanonicalHeightTateLimit
public import P.Consequences.R.RealDuplicationLogNormEstimate
public import P.Consequences.D.DuplicationMapGcdDiscriminantBound
public import P.Consequences.P.ProjectiveDuplicationOnShortCurves
public import P.Consequences.I.IteratedDuplicationHeightBounds
public import P.Consequences.B.BadPrimeDuplicationDeterminant
public import P.Consequences.D.DuplicationDeterminantPadicDivisibility
public import P.Consequences.D.DuplicationDeterminantNonvanishing
public import P.Consequences.D.DuplicationDeterminantBound
public import P.Consequences.D.DuplicationMonomialIndependence
public import P.Consequences.I.IntegralPointCountingByHeightAndRank
public import P.Consequences.C.CanonicalHeightViaDiscriminantFactor
public import P.Consequences.M.MordellCurveHeightLowerBound
public import P.Consequences.C.CanonicalVersusNaiveHeightComparison
public import P.Consequences.E.ExtendHeightBoundsToSmallCurves
public import P.Consequences.W.WeightedRadicalsAndDiscriminantPrimes
public import P.Consequences.P.PadicTranslationOfLocalPointConditions
public import P.Consequences.A.AffineRationalHeightStability
public import P.Consequences.S.SingularReductionDepthAndSlopeClasses
public import P.Consequences.N.NonsingularDuplicationCoprimality
public import P.Consequences.N.NonsingularReductionUnderSubtraction
public import P.Consequences.R.RationalWeierstrassVariableChange
public import P.Consequences.F.FourthSixthPrimitiveReduction
public import P.Consequences.S.ShortWeierstrassRescalingEquivalence
public import P.Consequences.P.PrimitiveShortWeierstrassReduction
public import P.Consequences.T.TorsionCardinalityByDoublingCollisions
public import P.Consequences.P.PrimitiveReductionForTorsionOrders
public import P.Consequences.H.HeightEstimatesFromPointMultiples

@[expose] public section

namespace ArithmeticResults

theorem point_count_of_primitive_radical (h : PrimitiveWeightedRadicalBound) : CanonicalHeightLowerBound2 :=
  point_count_assembly canonicalHeight_properties projective_x_duplication dupMap_gcd_dvd_four_mul_disc
    duplication_log_norm_bound duplication_products_linearIndependent evaluation_det_of_independence
    prime_pow_dvd_det not_prime_dvd_dupMap_gcd_nonsingular duplication_determinant_bound
    det_valuation_bound_of_gcd_bound iterated_duplication_height_bound duplication_naiveHeight_bound
    sub_avoids_singular_reduction reduction_bound_of_sub_closed four_multiples_of_subgroup_condition
    padic_point_results_of_valuation discr_bound_of_weighted_radical_bound mordell_height_lower_bound
    (extend_large_curve_bound_of_convergence canonicalHeight_properties.1 extend_large_curve_height_bound) h

theorem derived_count_of_primitive_radical (h : PrimitiveWeightedRadicalBound) : DiscriminantHeightLowerBound2 :=
  discriminant_bound_of_height_bound (point_count_of_primitive_radical h)

theorem scaled_torsion_of_primitive_radical (h : PrimitiveWeightedRadicalBound) : UniformTorsionOrderBound :=
  scaled_torsion_assembly canonicalHeight_properties projective_x_duplication dupMap_gcd_dvd_four_mul_disc
    duplication_log_norm_bound duplication_products_linearIndependent evaluation_det_of_independence
    prime_pow_dvd_det not_prime_dvd_dupMap_gcd_nonsingular duplication_determinant_bound
    det_valuation_bound_of_gcd_bound iterated_duplication_height_bound duplication_naiveHeight_bound
    sub_avoids_singular_reduction reduction_bound_of_sub_closed four_multiples_of_subgroup_condition
    padic_point_results_of_valuation discr_bound_of_weighted_radical_bound height_estimate_of_multiple_bounds
    rat_points_rescale_addEquiv exists_fourth_sixth_primitive_pair torsion_order_bound_of_primitive h

theorem torsion_bound_of_primitive_radical (h : PrimitiveWeightedRadicalBound) : UniformTorsionCardBound :=
  torsion_order_to_cardinality projective_x_duplication (scaled_torsion_of_primitive_radical h)

theorem integral_count_of_primitive_radical (h : PrimitiveWeightedRadicalBound) (hL : IntegralEllipticPointBound) :
    IntegralPointRankBound :=
  integral_point_count_of_height_bounds hL (point_count_of_primitive_radical h)
    (duplication_naiveHeight_bound canonicalHeight_properties.1 projective_x_duplication dupMap_gcd_dvd_four_mul_disc
      duplication_log_norm_bound)
    canonicalHeight_properties.2.2.1 canonicalHeight_properties.2.1 (torsion_bound_of_primitive_radical h)

theorem minimal_model_of_primitive_radical (hM : MinimalModelCommonScaleBound) (h : PrimitiveWeightedRadicalBound) :
    MinimalCurveCanonicalHeightLowerBound :=
  canonical_naive_height_diff_bound2 (point_count_of_primitive_radical h)
    (primitive_short_model_bound_reduction hM exists_rational_point_equiv_affine_x) canonicalHeight_properties
    affine_log_height_difference_bounded

end ArithmeticResults
