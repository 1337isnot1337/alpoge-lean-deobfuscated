/- Reading edition
Chains computable elimination bounds, cone height bounds and degree bounds to show the
main constants of the argument are computable functions, given a computable uniform
vanishing bound.
-/

module
public import P.AbelianHeights.C.ComputableConeHeightBound
public import P.AbelianHeights.C.ComputableHeightBoundAssembly
public import P.AbelianHeights.C.ComputableBoundViaSeparatedEmbeddingPoints
public import P.AbelianHeights.C.ComputableBalancedIntegralScaling
public import P.AbelianHeights.C.ComputablePowerBezoutHeightBounds
public import P.AbelianHeights.C.ComputableIntegralityHeightConstant
public import P.AbelianHeights.C.ComputablePowerBasisCoefficientBound
public import P.AbelianHeights.P.PolynomialPresentationCertificateChecker
public import P.AbelianHeights.C.ChartCertificateComputability
public import P.AbelianHeights.C.ComputablePowerBasisHeightBounds
public import P.AbelianHeights.C.ComputableTransitionEncodingBound
public import P.AbelianHeights.C.ComputableDiscriminantBounds
public import P.AbelianHeights.C.ComputableNormRatioNumeratorBound
public import P.AbelianHeights.C.ComputableWittBoundAssembly
public import P.AbelianHeights.C.ComputableConeArchimedeanBound
public import P.AbelianHeights.E.EffectivePrimitiveElementIndexBounds
public import P.AbelianHeights.C.ComputableChartRootProductBounds
public import P.AbelianHeights.C.ComputableChartNormRatioHeightBound
public import P.AbelianHeights.C.ComputablePolynomialListOperations
public import P.AbelianHeights.S.SparsePolynomialSemantics
public import P.AbelianHeights.C.ComputableEliminationHeightAssembly
public import P.AbelianHeights.C.ComputableHeightBoundConstants
public import P.AbelianHeights.C.ComputableExplicitHeightBoundFunction
public import P.AbelianHeights.C.ComputableTupleScalingFactor
public import P.AbelianHeights.C.ComputableCoverCertificateBounds
public import P.AbelianHeights.C.ComputableAmplifiedSizeBounds
public import P.AbelianHeights.W.WittLiftFrobeniusRelation
public import P.AbelianHeights.A.AtlasEvaluationNonvanishingAtPrime
public import P.AbelianHeights.C.ComputableExplicitHeightBound
public import P.AbelianHeights.C.ChartEncodingEquationEquivalence
public import P.AbelianHeights.C.ComputableTowerBoundForAtlasEquations
public import P.AbelianHeights.E.EffectiveWittHeightBoundAssembly
public import P.AbelianHeights.C.ComputableWittEliminationBounds
public import P.AbelianHeights.C.ComputableWeightedConeDegreeBound
public import P.AbelianHeights.C.ComputableChartBoundAssembly
public import P.AbelianHeights.C.ComputableConeHeightConstant
public import P.AbelianHeights.C.ComputableEffectiveEliminationBounds
public import P.AbelianHeights.E.EventualFrameHeightUpperAssembly
public import P.AbelianHeights.C.ComputableThetaHeightBound

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem computable_cone_constants : ComputableMarkedPointHeightBounds :=
  computable_chart_bound_assembly computable_cone_height_bound
    (cone_height_bound_computable exists_computable_height_bound computable_balanced_scaling
      computable_power_bezout_height_bound computable_cone_bound_exists computable_discriminant_bound_exists)
    (computable_bound_assembly computable_power_basis_bound computable_power_basis_height_bound)
    (computable_height_bound_of_computable computable_power_basis_height_bound)
    (computable_auxiliary_height_bounds2 computable_primitive_element_bounds exists_computable_tuple_scaling_bound
      exists_computable_height_bound2 computable_cone_bound_exists computable_discriminant_bound_exists)
    (computable_bound_from_hypotheses computable_power_basis_bound computable_power_basis_height_bound)
    (computable_transition_bound_of_coeffs computable_power_basis_height_bound) ratio_bezout_encoding_exists
    (computable_chart_ratio_height_bound computable_power_basis_height_bound) computable_numerator_bound
    integral_specialization_assembly

theorem computable_degree_bounds : computableCoverExists :=
  cover_from_certificates (check_sound sparse_polynomial_correctness)
    certificate_exists_for_all_systems (chart_certificate_computable polynomial_ops_computable)

theorem computable_elimination_of_vanishing (B : ℕ → ℕ) (hB : Computable B) (hC : ArithmeticCore.uniformIntegerVanishing B) :
    computableHeightGapExists :=
  computable_witt_bound_of_estimates
    (computable_witt_bound B hB hC exists_computable_effective_elimination2 computable_witt_elimination_bounds)
    computable_degree_bounds

theorem computable_reduction_chain (B : ℕ → ℕ) (hB : Computable B) (hC : ArithmeticCore.uniformIntegerVanishing B) :
    ComputableRegularFunctionHeightBound :=
  computable_explicit_height_bound (computable_elimination_of_vanishing B hB hC) ratio_bezout_encoding_valid
    computable_equation_bound witt_norm_product computable_chart_root_product_bounds
    frobenius_relation_holds atlas_eval_ne_zero_of_prime_bound witt_lift_satisfies_cone
    computable_cone_constants cone_height_bound computable_cone_height_bound

theorem exists_computable_level_constants (B : ℕ → ℕ) (hB : Computable B) (hC : ArithmeticCore.uniformIntegerVanishing B)
    (hθ : ComputableThetaConeBounds) :
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ rationalFunctionHeightBoundWith M₀ C :=
  computable_bound_assembly2 hθ (computable_reduction_chain B hB hC) exists_computable_cone_degree_bound
    relative_log_height_projective

theorem computable_final_assembly (B : ℕ → ℕ) (hB : Computable B) (hC : ArithmeticCore.uniformIntegerVanishing B)
    (hθ : ComputableThetaConeBounds) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ}
    (hMOneComputable : Computable₂ M₁) (hCOneComputable : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hMTwoComputable : Computable M₂) (h₁ : diagonalLogSumBoundWith M₁ C₁) (h₂ : FrameRealizabilityWithLevelBound M₂)
    (hd : diagonalThetaFactorization) : computableThetaHeightBound := by
  obtain ⟨C7, C₈, hMEightComputable, hCEightComputable, h₈⟩ := exists_computable_level_constants B hB hC hθ
  exact computable_theta_height_bound hMOneComputable hCOneComputable hMTwoComputable hMEightComputable hCEightComputable h₁ h₂ h₈ hd

end ArithmeticCore.AbelianHeights2
