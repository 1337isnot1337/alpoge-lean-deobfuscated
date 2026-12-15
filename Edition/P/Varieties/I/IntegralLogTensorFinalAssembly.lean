/- Reading edition
Instantiates the ingredient bundle with its component proofs and combines it with the
imported foundations to prove the integral logarithmic tensor expansion for general-type
generic points.
-/

import P.Varieties.I.IntegralJetBoundProof
import P.Varieties.D.DerivativeDeterminantRootLift
import P.Varieties.C.CommonChartForFamilies
import P.Varieties.T.TripleFormChartConsistency
import P.Varieties.P.PatchNonvanishingProof
import P.Varieties.C.ChartRepresentationProperty
import P.Varieties.S.SpanProductsNonzeroFromImports
import P.AdditionalResults.P.ProjectiveKernelAndCramerReduction
import P.Varieties.I.IntegralityCertificateExistence
import P.Varieties.D.DirectionalJetGrowthAssembly
import P.Varieties.E.ExceptionalPairBoundFromJetGrowth
import P.Varieties.U.UniformJetBoundAssembly
import P.Varieties.D.DerivativeMatrixIntegralityAssembly
import P.Varieties.S.SpecializationOfGeneratorsFromImports
import P.Varieties.P.ParameterCountInvarianceFromSpec
import P.Varieties.V.ValuationDominationFromImports
import P.Varieties.I.IndependentParameterExistence
import P.Varieties.M.MinimalTranscendenceModelAssembly
import P.Varieties.G.GeneralTypeDerivationIntegrality
import P.Varieties.L.LocalTranscendenceReductionProof
import P.Varieties.D.DeterminantControlFromLocalReduction
import P.Varieties.L.LatticeGrowthFromDeterminantControl
import P.Varieties.S.SmallValuationBoundFromLattice
import P.Varieties.I.IntegralLogTensorReduction
import P.Varieties.L.LogTensorInversionFromDescent
import P.Varieties.A.AdjoinElementHeightControl
import P.Varieties.G.GenericPointBaseChangeProof
import P.Varieties.G.GenericPointFromPrimeIdeal
import P.Varieties.F.FractionFieldGenericPointAssembly
import P.Varieties.G.GeneralTypeDescentFromSpecialization
import P.Varieties.H.HypersurfaceRelationWitness
import P.Varieties.R.RelationSpreadingToSpecializations
import P.Varieties.S.SpecializationNumberFieldBounds
import P.Varieties.A.AdaptedUniformBoundsAssembly
import P.Varieties.B.BoundedDenominatorGeneratorsProof
import P.Varieties.I.IntegralGeneratorsOfHomogeneousIdeals
import P.Varieties.H.HeightBoundFromUniformBounds
import P.Varieties.F.FirstCompanionFromGaloisBounds
import P.Varieties.F.FixedFieldFamilyFiniteness
import P.Varieties.R.ReductionValuationExistence
import P.Varieties.D.DvrJacobianBoundAssembly
import P.Varieties.R.ReductionValuationUniqueness
import P.Varieties.T.TameInertiaTrivialityProof
import P.Varieties.S.SemilinearAutomorphismUniqueness
import P.Varieties.G.GoodReductionBirationalFiniteness
import P.Varieties.D.DerivationFrameCoverConstruction
import P.Varieties.I.ImportedFoundationsInstance
import P.Varieties.O.OperatorModelAssembly

namespace ProjectiveVarieties2.B

theorem algebraic_component_inputs : FrameImplications where
  baseExport := integral_jet_bound_of_imports
  curveExport := jet_bound_after_root_adjunction
  heightExport := common_chart_for_family
  discExport := triple_form_consistency_holds
  baseExport2 := patch_nonvanishing_of_imports
  domExport := chart_representation_holds
  dom := span_products_nonzero_of_imports
  hValInfB := projective_result_of_kernel_and_cramer
  szpiroExport := integrality_certificates_exist
  localExport := directional_growth_bound_of_inputs
  globalExport := exceptional_pair_bound_of_jet_growth
  assembleExport := uniform_jet_bound_of_ingredients
  finalExport := derivative_matrix_integrality
  spec := spec_of_foundations
  drop := param_invariance_of_spec
  descend := transcendence_descent_of_foundations
  exists_independent_annihilator_tuple := independent_params_of_domination
  valuationExport := minimal_model_of_param_invariance
  adaptExport := general_type_derivation_integrality_of_inputs
  adapt := local_transcendence_reduction_of_imports
  indexedComponent := det_controlled_of_local_reduction
  latticeExport := lattice_growth_of_det_control
  integralityExport := small_valuation_bound_of_lattice
  growthExport := log_tensor_expansion_of_inputs
  auxExport := log_tensor_inversion_of_descent
  regimeExport := adjoin_height_control_of_imports
  areaExport := generic_point_base_change_of_imports
  periodExport := generic_point_exists_of_prime
  modelExport := fraction_field_generic_point
  comparisonExport := general_type_descends_of_inputs
  fieldData5 := hypersurface_relation_exists
  twistExport := relation_spreads_of_image_bounds
  countExport := specialization_number_field_bounds
  combineExport := adapted_uniform_bounds_of_inputs
  hypersurfaceExport := integral_generators_bounded_denominator_of_imports
  szpiroProofExport := normalized_generators_of_inputs
  importedHypersurfaceSzpiroProof := height_bound_of_local_equivalence
  companionExport2 := first_companion_of_galois_bounds
  squarefreeExport := fixed_field_family_finite_of_imports
  idempotenceCondition := exists_dvr_reduction_of_foundations
  jointExport := dvr_jacobian_bound_of_criterion
  companionExport := reduction_valuation_unique_of_bound
  dualExport := tame_inertia_trivial_of_imports
  secondExport := semilinear_auto_unique_of_inputs
  second_companion := second_companion_of_szpiro

theorem integral_log_tensor_expansion : IntegralLogTensorExpansion := uniform_frame_exists imported_foundations algebraic_component_inputs hVSpec3 (derivation_frame_cover_of_inputs SmoothHypersurfaces2.explicit_bounds_of_ingredients.smoothModelMonomial to_combined_input.latticeInput)

end ProjectiveVarieties2.B
