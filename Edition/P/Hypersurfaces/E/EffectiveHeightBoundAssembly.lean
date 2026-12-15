/- Reading edition
Combines height estimates and compactness inputs to obtain two effective conditions,
Szpiro and counting results, then derives both effective companions.
-/

import P.Hypersurfaces.S.SmoothHypersurfaceConclusions
import P.Hypersurfaces.E.EffectiveHeightAndCountingStatements
import P.Hypersurfaces.F.FermatFormSmoothnessExamples
import P.Hypersurfaces.E.EffectiveCompactnessFormulaInputs
import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
import P.Hypersurfaces.I.IntegralOrbitCompanionHypotheses
import P.Arithmetic.P.PointBoundsFinalAssembly
import P.Hypersurfaces.C.ComputabilityOfArithmeticOperations
import P.Hypersurfaces.W.WordPolynomialRepresentationBounds
import P.Hypersurfaces.E.EventualBoundsForAlgebraicExpressions
import P.Hypersurfaces.F.FieldEmbeddingTransferOfCertificates
import P.Hypersurfaces.D.DiagonalAbsoluteValueBoundAssembly
import P.Hypersurfaces.V.ValuativeIdealMembershipCertificates
import P.Hypersurfaces.E.EventualCertificateFromCells
import P.Hypersurfaces.U.UniversalFormParameterization
import P.Hypersurfaces.E.EventualBoundedFormRepresentations
import P.Hypersurfaces.H.HeightBoundFromIntegerRelation
import P.Hypersurfaces.E.EffectiveHeightScaleEstimates
import P.Hypersurfaces.H.HomogeneousRadicalExponentBound
import P.Hypersurfaces.C.ComputableEliminationBounds
import P.Hypersurfaces.I.IntegralFormParameterizationDescent
import P.Hypersurfaces.S.SizeArithmetic
import P.Hypersurfaces.F.FiniteExtensionForAlgebraicMatrices
import P.Hypersurfaces.E.EliminationBoundsForScaledForms
import P.Hypersurfaces.C.ComputableComplexSubstitutionBounds
import P.Hypersurfaces.L.LatticeBasisCoordinateEstimates
import P.Hypersurfaces.T.TraceBoundsForGaloisMatrixDescent
import P.Hypersurfaces.C.ComputableSuccessorWitness
import P.Hypersurfaces.D.DescentOfFormCoefficientBounds
import P.Hypersurfaces.E.EffectiveCoefficientHeightBound
import P.Hypersurfaces.E.EffectiveIntegralCoefficientReduction
import P.Hypersurfaces.H.HeightBoundsFromGoodReduction
import P.Hypersurfaces.N.NorthcottCountFromSizeFacts
import P.Hypersurfaces.B.BoxCountingForForms
import P.Hypersurfaces.D.DefinableFunctionClosure
import P.Hypersurfaces.D.DefinabilityOfBoundedPolynomialValues
import P.Hypersurfaces.I.IndependenceAndDerivativeDefinability
import P.Hypersurfaces.D.DefinabilityOfDiagonalRestrictions
import P.Hypersurfaces.D.DefinabilityOfJacobianCertificates
import P.Hypersurfaces.D.DefinableFormParameterization
import P.Hypersurfaces.D.DefinableCertificatePredicate
import P.Hypersurfaces.C.ComputableBoundsForFormRepresentations
import P.Hypersurfaces.P.ParameterHeightFromLocalEstimates
import P.Hypersurfaces.P.PrimitiveRecursiveParameterHeights
import P.Hypersurfaces.I.IntegralityOfVariableChanges
import P.Hypersurfaces.F.FiniteFormClassesFromEffectiveBounds
import P.Hypersurfaces.F.FiniteIntegralOrbitsFromJacobianBounds
import P.Hypersurfaces.C.CauchyBinetAndValuationCells

namespace SmoothHypersurfaces2.Vojta

theorem height_constants_input : EffectiveFormIngredients where
  C0 := arithmetic_computability
  C1 := word_polynomial_bounds
  hTwoLeC := eventual_expression_bounds
  FieldEmbeddingTransfer := field_embedding_transfer
  DiagonalAbsoluteValueEstimates := diagonal_absolute_value_bounds
  ValuativeCertificate := valuative_nullstellensatz_bound
  growthStatement := eventually_certificate_of_cells
  jacobian_encoding := universal_form_parameterization
  EventualFormRepresentation := eventual_form_representation
  InertiaFiniteness := log_height_le_of_bounded_relation
  D_one_pos := height_scale_estimates
  D1 := var_pow_mem_span_of_radical
  D2 := computable_elimination_bounds
  integral_jacobian_encoding := exists_integral_parameterization
  SizeArithmetic := computable_size_bound_of_relation
  annihilated_size_bound := exists_extension_with_small_height_form
  ScaledFormElimination := scaled_form_bound_of_elimination
  hUPowFive := complex_substitution_bounds
  LatticeBound := lattice_basis_coordinate_bound
  GaloisMatrixDescent := galois_matrix_descent_of_trace_bounds
  arithmeticConsequence := succ_witness_bound
  FormCoefficientDescent := base_form_size_bound_of_descent
  hUExp := effective_coefficient_height_bound
  hPowPos5 := second_effective_condition_of_bounds
  hUPowFifteen := szpiro_of_form_size_bound
  NorthcottCounting := northcott_card_le_exp
  FormCounting := form_count_bound

theorem height_estimates_input : EffectiveFormulaIngredients where
  hQZero2 := definable_closure_properties
  hGammaEq11 := bounded_value_formulas
  hIdentity15 := independence_and_derivative_formulas
  DiagonalRestrictionFormulas := diagonal_restriction_is_formula
  JacobianCertificateFormulas := bounded_jacobian_data_is_formula
  jacobian_formulas := definable_form_parameterization
  bounded_form_formulas := definable_certificate_predicate
  FormRepresentationCompactness := computable_form_representation_bound

theorem compactness_consequences : ValuationLogChartInputs :=
  have a := explicit_bounds_of_ingredients
  have x := analytic_component_inputs
  have l := algebraic_component_inputs
  ⟨x.first_component a.compactness, x.valuationResult a.uniformizer_step,
    x.frameHeightBound a.projective_height_bound (x.reg a.evaluation l.latticeInput) x.boundaryHeightBound, x.preservingFields a.smoothModelMonomial l.latticeInput,
    x.companionInput a.noetherNormalization a.common_pointwise_consequence
      (x.right_terminal_step a.exists_local_sheets_of_covering a.pointwiseInput a.slopeOneCover a.right_terminal_condition l.latticeInput) (x.logWeightEstimates a.base20)
      (x.below a.pointwise_conclusion a.terminal_consequence (x.independence a.penultimate_consequence)) x.uniform_bounds_of_system_bounds⟩

theorem effective_height_results : SIntegralFormHeightBound ∧ IntegerFormCoefficientBound ∧ Szpiro2 ∧ Count2 :=
  have l := algebraic_component_inputs
  cases_of_input_bound effective_compactness_input formula_calculus_input uniform_computable_bound_input height_estimates_input height_constants_input (cell_decomposition_from_height_tails ArithmeticCore.ImportedLogarithmicSpecialAck.local_normal_crossing_frame explicit_bounds_of_ingredients.compactness)
    (primrec_parameter_height_bound arithmetic_computability word_polynomial_bounds (log_height_le_of_bounded_relation word_polynomial_bounds) (log_height_bound_of_local_estimates (diagonal_absolute_value_bounds word_polynomial_bounds)) ArithmeticCore.PointBounds2.explicit_tangent_and_radical_bounds) (uniform_frame_exists smooth_hypersurfaces_result l compactness_consequences)
    l.substitutionLaws (l.goodReduction2 l.substitutionLaws) l.elimination2 l.heightInput l.sizeHeightComparison (l.substitutionBounds l.substitutionLaws)
    (l.traceDual l.heightInput) l.basisInput

theorem first_effective_condition : SIntegralFormHeightBound := effective_height_results.1
theorem second_effective_condition : IntegerFormCoefficientBound := effective_height_results.2.1
theorem importedHypersurfaceSzpiroProof : Szpiro2 := effective_height_results.2.2.1
theorem count2 : Count2 := effective_height_results.2.2.2
theorem first_effective_companion : CountIntegralOrbits :=
  finite_classes_of_effective_bound arithmetic_computability algebraic_component_inputs.substitutionLaws (integral_change_of_variables algebraic_component_inputs.substitutionLaws) (northcott_card_le_exp algebraic_component_inputs.sizeHeightComparison) first_effective_condition
theorem second_effective_companion : FiniteOrbitsOfJacobianCondition :=
  have l := algebraic_component_inputs
  have hLAux := l.substitutionLaws
  have ge := l.interp (l.heightDerivation l.elimination2 hLAux (l.goodReduction2 hLAux) (uniform_frame_exists smooth_hypersurfaces_result l compactness_consequences) compactness_consequences.frameHeightBound l.sizeHeightComparison
    (l.specialize4 hLAux l.patchState l.sizeHeightComparison l.specialized_root_bound))
  second_effective_companion_of_bounds hLAux l.heightInput (l.substitutionBounds hLAux) l.transferCert (l.decomposition2 hLAux l.heightInput l.sizeHeightComparison (l.base_bound l.elimination2 hLAux l.heightInput)
    (l.substitutionBounds hLAux) (l.complexSubstBounds hLAux) (l.sectionFamily_exists l.heightInput (l.dualBasis l.reduced) (l.traceDual l.heightInput) l.basisInput)
    l.localInput ge)

end SmoothHypersurfaces2.Vojta

namespace SmoothHypersurfaces2.EffectiveCase2

theorem first_effective_condition : SIntegralFormHeightBound := Vojta.first_effective_condition
theorem second_effective_condition : IntegerFormCoefficientBound := Vojta.second_effective_condition
theorem importedHypersurfaceSzpiroProof : Szpiro2 := Vojta.importedHypersurfaceSzpiroProof
theorem count2 : Count2 := Vojta.count2
theorem first_effective_companion : CountIntegralOrbits := Vojta.first_effective_companion
theorem second_effective_companion : FiniteOrbitsOfJacobianCondition := Vojta.second_effective_companion

end SmoothHypersurfaces2.EffectiveCase2
