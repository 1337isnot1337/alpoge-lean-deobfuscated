/- Reading edition
Packages every proved step into the auxiliary ingredient bundle and derives that imported
models are cofinite, full pair witnesses exist, and Gauss point properties hold.
-/

import P.Arithmetic.I.IngredientBundleAndRayModel
import P.Arithmetic.G.GaussNormAndCoefficientReduction
import P.Arithmetic.G.GaussUnitCharacterization
import P.Arithmetic.V.ValuationAgreesWithGaussOnAeval
import P.Arithmetic.G.GaussValuationOnPolynomials
import P.Arithmetic.V.ValuationUnitsOnAlgebraics
import P.Arithmetic.V.ValueGroupDivisibility
import P.Arithmetic.T.TensorValuationExtension
import P.Arithmetic.A.ApproximationFromSmallBasisProof
import P.Arithmetic.B.BoundOnValuationExtensions
import P.Arithmetic.F.FieldExtensionReductionAssembly
import P.Arithmetic.R.ResidueFieldOfFieldValuation
import P.Arithmetic.F.FiniteOrderAutomorphismEigenvectors
import P.Arithmetic.G.GaloisIndependenceAndEvalMatrices
import P.Arithmetic.E.ExtensionValuationAssembly
import P.Arithmetic.G.GaussUnitIndexStep
import P.Arithmetic.O.OrthonormalFamiliesAndGaussValuation
import P.Arithmetic.W.WeightBoundFromOrbitData
import P.Arithmetic.S.SeparableApproximationOfMonic
import P.Arithmetic.D.DerivationGaussBounds
import P.Arithmetic.D.DerivativeIdealStepProof
import P.Arithmetic.L.LargeDefectReductionProof
import P.Arithmetic.P.PoleDegreeFinitenessAssembly
import P.Arithmetic.R.ResidueSettingFromMeanData
import P.Arithmetic.C.ConstantLiftValuationAssembly
import P.Arithmetic.U.UnitSubobjectScalingAndSup
import P.Arithmetic.C.CharpolyIntegralityOverAdjoin
import P.Arithmetic.I.IntegralRelationsAndResidues
import P.Arithmetic.C.ChartPropertiesFromEquivalence
import P.Arithmetic.B.BlockDeterminantsAndProductBases
import P.Arithmetic.R.RationalFunctionProductTransfer
import P.Arithmetic.R.ReductionModelSpanAssembly
import P.Arithmetic.N.NodalDiscriminantAssembly
import P.Arithmetic.P.PlacesOfRationalFunctionFields
import P.Arithmetic.R.ResidueDiskRootCount
import P.Arithmetic.R.RelativeHeightBoundsProof
import P.Arithmetic.P.PoleDegreeAsFiniteSum
import P.Arithmetic.S.SeparatingFunctionsAndGermUniqueness
import P.Arithmetic.T.TranscendenceAvoidanceProof
import P.Arithmetic.B.BranchCentreReductionProof
import P.Arithmetic.G.GoodCoordinateBoundAssembly
import P.Arithmetic.C.ConjugationStepProof
import P.Arithmetic.P.PlanePointsInBox
import P.Arithmetic.T.TangentSolutionStepProof
import P.Arithmetic.O.OrthonormalBasisReduction
import P.Arithmetic.P.PoleMultipleDivisorSecondCopy
import P.Arithmetic.P.PoleMultipleDivisorSpaces
import P.Arithmetic.G.GenericCoordinateAssembly
import P.Arithmetic.P.PointFibreCountBound
import P.Arithmetic.L.LocalModelFromChartsProof
import P.Arithmetic.C.CoverGermFactsProof
import P.Arithmetic.M.MonomialDependenceOfInputs
import P.Arithmetic.I.InterpolationSlopeBound
import P.Arithmetic.R.ReductionDataStatementProof
import P.Arithmetic.L.LocalSubringReductionStep
import P.Arithmetic.E.ExistsGenericConstant
import P.Arithmetic.C.ConstantBoundToHeightAssembly
import P.Arithmetic.A.AtlasFinitenessInput
import P.Arithmetic.M.MainReductionAssembly
import P.Arithmetic.S.SeparatedPoleChoiceProof
import P.Arithmetic.P.PoleFunctionAffineNormalization
import P.Arithmetic.V.ValuationOnConstantsExtension
import P.Arithmetic.S.SeparatedPoleFunctions
import P.Arithmetic.A.AffineGaussNormalisation
import P.Arithmetic.F.FilteredChartTreeProof
import P.Arithmetic.G.GlobalHeightReductionProof
import P.Arithmetic.B.BranchCentreProof
import P.Arithmetic.F.FrameDifferentOrderProof
import P.Arithmetic.L.LocalUpCountIdentityProof
import P.Arithmetic.L.LocalRadicalOrderBoundProof
import P.Arithmetic.B.BranchPartitionProof
import P.Arithmetic.D.DisjointBranchGenusProof
import P.Arithmetic.G.GenusSumIdentityAssembly
import P.Arithmetic.R.RefinedNodalModelProof
import P.Arithmetic.G.GaussianModelTransitiveProof
import P.Arithmetic.G.GaloisActionOnWeightedCopies
import P.Arithmetic.S.SetupStepProof
import P.Arithmetic.M.MeanValueScaledPoints
import P.Arithmetic.U.UnitCoefficientGaussValuation
import P.Arithmetic.C.CofiniteUnitValuationsOnModules
import P.Arithmetic.G.GaloisActionOnResidueReductions
import P.Arithmetic.B.BoundedConstructionAssembly

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

theorem gauss_valuation_and_basis_steps : GaussValuationAndBasisSteps where
  baseInput7 := gauss_norm_step_holds
  localInput6 := gauss_unit_characterization
  globalInput3 := valuation_eq_gauss_on_aeval
  comparisonInput7 := rational_function_extension_holds
  reductionInput3 := valuation_extension_holds
  auxiliaryInput5 := extension_value_group_holds
  fieldData4 := extends_tensor_valuation_of_gauss
  ringData := approximation_from_small_basis_holds2
  chartData7 := extension_count_holds
  schemeInput := function_field_reduction_assembly
  hSchemeData := reduction_of_standard_charts_holds
  baseConditions := automorphism_valuation_assembly
  localConditions := galois_independence_step
  globalConditions := extension_assembly_holds
  comparisonData6 := gauss_unit_index_step
  reductionData2 := orthonormal_basis_assembly
  auxiliaryData5 := weight_bound_of_orbit_data
  mapData := separable_reduction_holds
  pointData6 := derivation_bound_holds
  familyData3 := derivative_ideal_step_holds
  parameterData2 := large_defect_reduction_holds
  degreeData := pole_degree_finiteness_assembly
  coefficientData := residue_setting_of_mean_data
  evaluationData2 := constant_lift_valuation_assembly
  relationData2 := unit_subobject_of_reduction
  normalizationData := integral_element_bound_assembly
  boundData2 := integral_closure_statement_holds
  estimateData2 := chart_properties_from_equiv_holds
  scaleInput2 := product_basis_construction
  scalingData := rational_function_product_transfer
  hScaledData2 := reduction_model_span_statement
  geometryInput := nodal_discriminant_assembly
  curveData2 := pole_degree_of_transcendental
  planeData := diskRootCount_eq_rootMultiplicity
  coordinateData4 := relative_height_bounds_hold
  polynomialData := pole_degree_statement_holds
  heightData2 := germ_uniqueness_generic_roots2
  first4 := transcendence_avoidance_holds2
  boxData3 := branch_centre_reduction
  boxBounds := good_coordinate_bound_assembly
  planePointInput := conjugation_step_holds
  planePointsInBox := plane_points_in_box
  planePointEstimate := tangent_solution_step
  curveEstimate2 := reduction_basis_holds
  heightEstimate2 := pole_space_statement_holds
  degreeEstimate := genus_bound_differential_reduction_holds
  coefficientEstimate := generic_coordinate_assembly
  evaluationEstimate := point_fibre_count_bound
  localData16 := local_model_from_charts_holds
  placeData6 := cover_germ_facts_holds
  valuationData5 := monomial_dependence_of_inputs
  orderData := interpolation_slope_bound
  localBounds := nodal_branch_statement_holds
  placeBounds2 := local_subring_reduction_step
  valuationBounds2 := exists_generic_constant
  orderBounds := fibre_interpolation_assembly
  second2 := atlas_finiteness_input
  radicalInput := main_reduction_assembly2
  localScaleData := separated_pole_choice_exists
  localScaleInput := pole_function_bound
  scaleConditions := valuation_constant_extension
  scaleBounds3 := separated_pole_statement_holds
  localScaleEstimate := affine_inverse_statement_holds
  radicalEstimate := filtered_chart_tree_exists
  orderEstimate := global_height_reduction2
  radicalOrderData := branch_centre_exists2
  radicalOrderInput := frame_different_order
  localScaleReduction := local_up_count_identity
  radicalOrderBoundOfLocalScale := local_radical_order_bound_holds
  radicalOrderEstimate := branch_partition_exists
  localComparison := disjoint_branch_genus_bound
  globalComparison := genus_sum_identity_assembly
  combinedBounds := refined_nodal_model_exists
  finalReduction2 := gaussian_model_transitive
  setupInput := galois_copy_statement_holds
  hSetup9 := exists_local_parameter_of_model
  initialData8 := mean_value_statement_holds
  intermediateData2 := unit_coefficient_assembly
  compatibilityData := module_comparison_assembly
  conclusionInput := galois_action_reduction
  conclusionData := bounded_construction_assembly

theorem done : FunctionFieldInputs → NormMeanDegreeAxioms → ImportedModelsCofinite ∧ TransitivityStatement ∧ GaussPointProperties := joint_conclusions_of_parameter_estimates gauss_valuation_and_basis_steps

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
