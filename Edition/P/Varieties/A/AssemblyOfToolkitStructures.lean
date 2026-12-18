/- Reading edition
Assembles the arithmetic computability toolkit and the definability toolkit from their
component inputs, including polynomial bounds, embedding transfers, absolute value bounds
and formula calculus facts.
-/

import P.Varieties.L.LinearFormsAvoidingZeroLocus
import P.Varieties.J.JacobianInConductorOfAdjoin
import P.Varieties.C.ConductorBoundAssembly
import P.Varieties.L.LevelFromConductorBounds
import P.Varieties.S.SmoothnessCriterionViaDualising
import P.Varieties.Z.ZeroLocusRecursionInput
import P.Varieties.C.CompleteIntersectionCriterionAssembly
import P.Varieties.N.NiceSystemSpanInvariance
import P.Varieties.C.ComputableLinearFormAvoidance
import P.Varieties.F.FieldEmbeddingTransferForForms
import P.Varieties.D.DescentOfCertificatesAlongInjections
import P.Varieties.E.EventuallyValidSpecializations
import P.Varieties.D.DefinabilityOfPolynomialFamilies
import P.Varieties.F.FormulaPolynomialFamilyClosure
import P.Varieties.D.DefinableFormExpansionClosure
import P.Varieties.D.DefinabilityOfAdaptedKernelData
import P.Varieties.D.DefinableSmoothnessData
import P.Varieties.D.DefinabilityOfApproximationCondition
import P.Varieties.D.DefinableCanonicalReductionData
import P.Varieties.D.DefinableLocalChartRelations
import P.Varieties.D.DefinableLabelSymmetry
import P.Varieties.D.DefinableRationalCertificates
import P.Varieties.C.ComputableRepresentationBoundForForms
import P.Varieties.D.DefinabilityOfAlgebraicEntryCondition
import P.Varieties.D.DefinabilityOfDenominatorCondition
import P.Varieties.G.GeometricAssemblyOfSymmetryData
import P.Varieties.C.ComputableMonotoneMajorant
import P.Varieties.E.EventualWitnessFromValuationCriterion
import P.Varieties.C.CertificateTransferAlongEmbeddings
import P.Varieties.C.ComputableBoundClosureProperties
import P.Varieties.A.AbsoluteValueBoundsForEffectiveForms
import P.Varieties.M.MatrixEntriesAlgebraicOverCoefficients
import P.Varieties.C.CompletenessOfBoundedExpressions
import P.Varieties.L.LabelSymmetryFromGeometricInputs
import P.Varieties.C.CompleteExistenceOfTranscendenceWitness
import P.Varieties.R.RowScheduleGrowthBounds
import P.Varieties.S.SizeAtMostArithmeticBounds
import P.Varieties.E.ExtendedGridPointConstruction
import P.Varieties.K.KernelTestConstruction
import P.AdditionalResults.M.MatrixSubstitutionAndHeightBounds
import P.Varieties.F.FormSizeBoundOverExtensionFields
import P.Varieties.M.MainTheoremFromUniformWitnessBound
import P.Varieties.U.UniformNonsingularMinorExistence
import P.Varieties.L.LocalReductionFromNonsingularMinor
import P.Varieties.B.BoundedExponentSearchAssembly
import P.Varieties.C.CountingBoundFromCompleteness
import P.Varieties.U.UniformLocalLevelAfterExtension
import P.Varieties.C.CountingBoundFromDenominators
import P.Varieties.L.LinearChangeSizeBounds
import P.Varieties.S.SmallTransformFromHeightBound
import P.Varieties.B.BoundedDenominatorForTransformMatrix
import P.Varieties.C.ClearingDenominatorsOfTransforms
import P.Varieties.C.CombinedReductionTheoryEstimate
import P.Varieties.F.FormSizeBoundInDegenerateCase
import P.Varieties.S.ScaledCoefficientSizeBounds
import P.Varieties.G.GlobalMinimalModelFromLocal
import P.Varieties.U.UpgradingFormSizeBounds
import P.Varieties.H.HomogeneousIdealCountingBound
import P.Varieties.E.EffectiveCaseFromCounting
import P.Hypersurfaces.C.ComputabilityOfArithmeticOperations
import P.Hypersurfaces.W.WordPolynomialRepresentationBounds
import P.Hypersurfaces.E.EventualBoundsForAlgebraicExpressions
import P.Hypersurfaces.F.FieldEmbeddingTransferOfCertificates
import P.Hypersurfaces.D.DiagonalAbsoluteValueBoundAssembly
import P.Hypersurfaces.V.ValuativeIdealMembershipCertificates
import P.Hypersurfaces.E.EffectiveHeightScaleEstimates
import P.Hypersurfaces.H.HomogeneousRadicalExponentBound
import P.Hypersurfaces.S.SizeArithmetic
import P.Hypersurfaces.L.LatticeBasisCoordinateEstimates
import P.Hypersurfaces.T.TraceBoundsForGaloisMatrixDescent
import P.Hypersurfaces.C.ComputableSuccessorWitness
import P.Hypersurfaces.N.NorthcottCountFromSizeFacts
import P.Hypersurfaces.D.DefinableFunctionClosure
import P.Hypersurfaces.D.DefinabilityOfBoundedPolynomialValues
import P.Hypersurfaces.I.IndependenceAndDerivativeDefinability
import P.Hypersurfaces.D.DefinabilityOfDiagonalRestrictions
import P.Hypersurfaces.D.DefinabilityOfJacobianCertificates
import P.Hypersurfaces.E.EffectiveCompactnessFormulaInputs
import P.Varieties.C.CompactnessAndDirectionAssembly
import P.Varieties.D.DefectIdealIrreducibility

open SmoothHypersurfaces2.Vojta

namespace ProjectiveVarieties2.E

theorem height_constants_input : EffectiveFormIngredients where
  conductorInput := exists_linear_forms_avoiding_zeros
  conductorAux := jacobian_mul_integral_mem_adjoin
  conductor := jacobianConductorProperty_of_tools
  level := level_of_conductor
  isSmooth_iff_imported := dualising_smoothness_criterion_holds
  recursionInput := recursion_input_holds
  recursionAux := lci_criterion_of_estimates
  recursiveConclusion := determinant_criterion_assembly
  jacobianInput := computable_avoidance_bound
  extensionInput := field_embedding_transfer_forms
  descentInput := descend_certificate_along_injection
  recursionSupplement := local_chart_eventual_of_criteria
  searchInput := polynomial_definability_holds
  searchAux := polynomial_family_closure_of_formulas
  searchStep := definable_forms_closure_assembly
  jointSearchInput := adapted_kernel_definable
  jointSearchAux := smoothness_laws_hold
  combineSearch := approximation_condition_is_formula
  searchStepInput := canonical_data_definable
  searchPair := local_chart_laws_hold
  searchStepAux := label_symmetry_laws_hold
  searchCondition := rational_certificate_definable
  search := computable_form_representation_bound2
  initialSearchResult := algebraic_entry_condition_is_formula
  recursiveSearchResult := denominator_condition_is_formula
  extensionSearchResults := geometric_assembly_laws
  valuationInput := exists_computable_monotone_majorant2
  tensorValuationConsequence := eventual_witness_of_valuation_criterion
  valuationAux := certificate_transfer_of_embedding
  directionInput2 := computable_bound_closure
  directionAux := effective_value_bound_computable
  initialComplete := matrix_entries_bounded_complete
  recursiveComplete := bounded_expression_complete
  extensionComplete := complete_of_geometric_inputs
  tensorComplete := transcendence_witness_complete
  gridInput := rowSchedule_bound_holds
  gridAux := bounded_right_inverse_assembly
  exists_bounded_coeffs_det_ne_zero := extended_grid_point_exists
  integralJacobianEncoding := computable_kernel_bound
  polynomialHeightBound2 := polynomial_bound_of_parameter_heights
  formSizeBoundOverExtension := form_size_bound_over_extension
  tensorFormSizeBound := main_of_uniform_witness_bound
  comparisonInput2 := exists_nonsingular_minor_uniform
  comparisonBound := local_model_implies_integrality
  initialDescent := uniform_bound_of_computable_search
  recursiveDescent := counting_bound_of_complete
  combineDescent := exists_bounded_extension_level
  derive2 := controlledApproxBound_of_integralModelCertificates
  descentAux := transformed_form_size_bounds
  descentConclusion := exists_small_transform_of_height
  combineAuxiliaryBounds := exists_bounded_denominator_transform
  gridConsequence := clear_denominators_of_transform
  tensorDescent := combined_reduction_estimate
  baseFormSizeBoundZero := form_size_bound_of_b_zero
  baseFormSizeBoundPos := scaled_bound_holds
  formBoundInput := exists_global_minimal_model
  boundOfFormSize := upgrade_form_size_bound_of_monotone
  effectiveHeightInput := bounded_height_ideal_count
  effective_height_results := effective_cases_of_size_bounds

theorem arithmetic_toolkit_holds : ArithmeticToolkit :=
  have l := SmoothHypersurfaces2.algebraic_component_inputs
  ⟨arithmetic_computability, word_polynomial_bounds, eventual_expression_bounds word_polynomial_bounds, field_embedding_transfer, diagonal_absolute_value_bounds word_polynomial_bounds, valuative_nullstellensatz_bound word_polynomial_bounds, height_scale_estimates, var_pow_mem_span_of_radical, computable_size_bound_of_relation arithmetic_computability height_scale_estimates word_polynomial_bounds, lattice_basis_coordinate_bound,
    galois_matrix_descent_of_trace_bounds arithmetic_computability height_scale_estimates l.heightInput lattice_basis_coordinate_bound (l.traceDual l.heightInput) l.basisInput, succ_witness_bound arithmetic_computability height_scale_estimates, northcott_card_le_exp l.sizeHeightComparison⟩

theorem definability_toolkit_holds : DefinabilityToolkit :=
  have k := formula_calculus_input
  have m := definable_closure_properties k
  have v := bounded_value_formulas k m
  ⟨k, effective_compactness_input, uniform_computable_bound_input, m, v, independence_and_derivative_formulas k m, diagonal_restriction_is_formula k m v, bounded_jacobian_data_is_formula k m v (independence_and_derivative_formulas k m) (diagonal_restriction_is_formula k m v)⟩

end ProjectiveVarieties2.E
