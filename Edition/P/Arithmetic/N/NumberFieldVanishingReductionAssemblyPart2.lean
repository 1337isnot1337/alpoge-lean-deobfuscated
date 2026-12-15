/- Reading edition
Combines integral generator estimates, bounded coordinate and norm polynomials, Witt root
lifting and vanishing transfer to establish the explicit number field reduction.
-/

module
public import P.Arithmetic.N.NumberFieldVanishingAssemblyPart2
public import P.Arithmetic.I.IntegerCoordinateReductionEstimatesPart2
public import P.Arithmetic.W.WittMatrixSubstitutionFrobeniusPart2
public import P.Arithmetic.E.ExactWeightsUnderWittMatrixSubstitutionPart2
public import P.Arithmetic.E.EvaluationOfWittMatrixSubstitutionPart2
public import P.Arithmetic.U.UniformWittWeightShiftPart2
public import P.Arithmetic.W.WittRelationSpaceSubstitutionPart2
public import P.Arithmetic.P.PowerBasisCoordinateHeightBoundsPart2
public import P.Arithmetic.W.WittAdicCompletenessAndRootLiftingPart2
public import P.Arithmetic.B.BoundedMonicModelOfIntegralGeneratorPart2
public import P.Arithmetic.B.BoundedIntegralNormPolynomialPart2
public import P.Arithmetic.W.WittNormPolynomialFactorizationPart2
public import P.Arithmetic.N.NullSubmoduleMapTransferPart2
public import P.Arithmetic.S.SmallIntegralPrimitiveGeneratorPart2
public import P.Arithmetic.W.WittCoordinateRelationEvaluationPart2
public import P.Arithmetic.P.PrimitiveElementConstantBoundsPart2
public import P.Arithmetic.W.WittVanishingTransferToNumberFieldsPart2
public import P.Arithmetic.B.BoundedBezoutDenominatorPart2
public import P.Arithmetic.I.IntegerCoordinatePolynomialBoundsPart2
public import P.Arithmetic.W.WittEmbeddingsFromSimpleRootsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore

theorem number_field_vanishing_reduction :
    numberFieldVanishingReduction importedBlockSize :=
  vanishing_reduction_of_auxiliary_inputs (primitive_element_data_of_auxiliary) (exists_generator_of_finrank_eq) (exists_bounded_monic_model) (bounded_denominator) (power_basis_coordinate_height_bound) (exists_bounded_norm_polynomial2) (arithmetic_reduction2) (witt_embeddings_of_simple_root_lifts) (exists_witt_lift_of_simple_root2) (integer_coordinate_conditions) (number_field_vanishing_of_integer) (witt_subst_monomial_mem_exact_weight) (eval_comp_witt_matrix_subst2) (witt_matrix_subst_frobenius_lift_X) (map_null_le_of_compatible2) (weight_at_most_shift_of_inf) (relation_space_map_le_of_witt_subst witt_subst_monomial_mem_exact_weight eval_comp_witt_matrix_subst2) (witt_coordinate_relation_eval) (norm_polynomial_eq_prod_linear_forms)

end ArithmeticCore
