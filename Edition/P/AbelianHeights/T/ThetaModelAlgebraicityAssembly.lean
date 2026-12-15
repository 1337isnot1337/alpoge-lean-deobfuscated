/- Reading edition
Combines theta model inputs, an algebraicity statement at every positive level, and base
change of relative heights into a packaged height result whose precise content is defined
elsewhere.
-/

module
public import P.AbelianHeights.L.LocalHeightBoundAssembly
public import P.AbelianHeights.A.ArchimedeanThetaLogBound
public import P.AbelianHeights.T.ThetaFunctionFieldEvaluationPart2
public import P.AbelianHeights.M.ModelJacobianFormScaling
public import P.AbelianHeights.D.DiscreteValuationAlongIntermediateFields
public import P.AbelianHeights.H.HenselianFromUniqueValuationExtension
public import P.AbelianHeights.D.DifferentialFormScalarBaseChange
public import P.AbelianHeights.G.GaussValuationExtension
public import P.AbelianHeights.C.CompletionHenselianDiscreteValuation
public import P.AbelianHeights.D.DVRTransferAlongRingEquivalence
public import P.AbelianHeights.H.HenselianValuationExtensionUniqueness
public import P.AbelianHeights.N.NormCharacterizationOfIntegrality
public import P.AbelianHeights.V.ValuationExtensionUniqueness
public import P.AbelianHeights.P.ProjectiveCoordinateNormalization
public import P.AbelianHeights.L.LocalExtensionAssembly
public import P.AbelianHeights.D.DerivationExtensionAndGaloisTools
public import P.AbelianHeights.H.HeightBaseChangeScaling
public import P.AbelianHeights.L.LogarithmicTopFormBaseChange
public import P.AbelianHeights.T.ThetaEvaluationOfScalarsAlmostEverywhere
public import P.AbelianHeights.P.PeriodicQuotientConstancy
public import P.AbelianHeights.I.ImportedTopFormProportionality
public import P.AbelianHeights.T.TameExtensionsOfHenselianDVRs
public import P.AbelianHeights.T.ThetaModelBaseChange
public import P.AbelianHeights.P.PrimeDegreeValuationGenerator
public import P.AbelianHeights.F.FinitePlaceLogBound
public import P.AbelianHeights.L.LogDerivativeIntegralityBound
public import P.AbelianHeights.F.FiniteLogNormLowerBound
public import P.AbelianHeights.T.ThetaFunctionNonvanishing
public import P.AbelianHeights.L.LogHeightLocalDecomposition
public import P.AbelianHeights.L.L2QuotientEntireness
public import P.AbelianHeights.P.PeriodicThetaJacobianQuotients

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem theta_height_result_of_inputs (hIn : thetaModelInputs)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), AlgebraicElementsAreRational g M hM)
    (hBC : relHeightBaseChange) : formHeightThetaHeightBound :=
  height_bound_assembly hIn theta_not_identically_zero jacobian_scales_with_form
    l2_quotient_entire jacobian_periodic_quotient jacobian_const_of_quotient imported_top_form_assembly
    exists_gauss_valuation_extension projective_coord_normalization
    (dlog_denominator_bound completion_henselian_extension completion_to_extension_statement
      local_extension_bound henselian_two_valuations_false
      valuationSubring_eq_of_comap_eq isDVR_comap_mono_intermediateField
      henselian_of_unique_valuation_extension derivation_integrality_transfer
      integral_iff_norm_integral tame_extension_presentation prime_degree_generator
      dlog_bound_of_deriv_bound)
    log_lattice_lower_bound_descent form_scalar_relation_base_change finite_place_bound_of_inputs
    le_finLogNorm_of_local_bounds const_jacobian_norm_lower_bound eval_algebraMap_ae
    archimedean_log_bound log_height_bound_assembly baseChange_thetaModel log_height_scales_by_degree hAlg hBC

end ArithmeticCore.AbelianHeights2
