/- Reading edition
Combines complex uniformization, a torsion discriminant identity and power series
coefficient constraints to derive a factorization involving a power of the difference from
a special j-value.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts
public import P.Consequences.T.TorsionSeriesHeightEstimateAssembly
public import P.Consequences.S.SpecialJFamilySeriesDescent
public import P.Consequences.V.VeluIsogenyCMSeriesExpansions
public import P.Consequences.F.FormalTorsionSeriesFromUniformization
public import P.Consequences.I.IsogenousCurveOfSpecialJLaurentFamily
public import P.Consequences.S.SpecialJTorsionReduction
public import P.Consequences.S.SpecialJTorsionRescalingAndReduction
public import P.Consequences.C.CyclicInvariantUnderVariableChange
public import P.Consequences.T.TorsionRescalingAndCoordinatePowerSums
public import P.Consequences.S.SpecialJCyclicQuotientInvariants
public import P.Consequences.V.VeluDifferentialReduction
public import P.Consequences.P.PrimeTorsionMultipleCoordinates
public import P.Consequences.P.PowerSeriesCoefficientDerivation
public import P.Consequences.C.CubicDifferentialOperatorRigidity
public import P.Consequences.W.WeierstrassDifferentialIdentities
public import P.Consequences.T.TorsionDiscriminantSpecialization
public import P.Consequences.C.CyclicQuotientDiscriminantIdentity
public import P.Consequences.O.OddDivisionPolynomialReduction
public import P.Consequences.D.DivisionPolynomialMultiplicationFormula
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.T.TorsionProductsAndLargeImage

@[expose] public section

namespace ArithmeticResults

private theorem complex_uniformization_of_p_fibers : ComplexUniformization3 :=
  uniformization_of_wp_fibers weierstrassP_surjective_and_fibers

private theorem torsion_discriminant_product : TorsionQuotientDiscriminantIdentity :=
  torsion_identity_by_specialization
    (quotient_identity_of_lattice_product exists_complex_weierstrass_periods complex_uniformization_of_p_fibers
      (discriminant_product_of_wp_fibers weierstrassP_surjective_and_fibers))

private theorem special_j_torsion_invariants : SpecialJQuotientInvariants :=
  special_j_quotient_of_uniformization complex_uniformization_of_p_fibers

private theorem special_j_series_coeff_relations : SpecialJQuotientLinearCoefficients :=
  velu_differential_reduction special_j_torsion_specialization special_j_torsion_invariants
    torsion_discriminant_product torsion_multiple_x_condition quotient_curve_derivation_witness
    linear_cubic_differential_eq_zero weierstrass_linear_reduction velu_summand_differential_identity
    isogeny_differential_pullback

private theorem exists_torsion_power_series : TorsionInvariantExpansionExists :=
  special_j_family_series_descent special_j_torsion_specialization
    (special_torsion_rescaling_of_inputs cyclic_invariant_variable_change
      (odd_division_of_mul_formula division_polynomial_mul_formula))
    (torsion_rescaling_of_disc_hypothesis torsion_discriminant_product)

private theorem torsion_series_linear_coeff_condition : TorsionExpansionPrimeSlope :=
  cm_isogeny_linear_coeff_theorem torsion_discriminant_product
    (specialJ_prime_norm_result special_j_torsion_specialization special_j_torsion_invariants
      special_j_series_coeff_relations)

theorem special_j_torsion_factorization : AdaptedTorsionInvariantExpansion :=
  torsion_estimate_of_series_and_height exists_torsion_power_series torsion_series_linear_coeff_condition
    formal_torsion_series_condition

end ArithmeticResults
