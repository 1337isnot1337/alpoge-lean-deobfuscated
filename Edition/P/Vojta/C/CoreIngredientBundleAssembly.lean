/- Reading edition
Packages the many previously proved component statements into the single ingredient bundle
used by the main argument, by listing each proved result as a field.
Warning: `definability_and_height_statements` states no slope. It is the assembled
`DefinabilityAndHeightStatements` bundle.
-/

import P.Vojta.I.IngredientBundleAndMainExplicitBounds
import P.Vojta.I.InterleavedSequencesAndCompactness
import P.Vojta.C.ComplexEmbeddingFactsAssembly
import P.Vojta.O.OpenComplementViaDiagramCodes
import P.Vojta.G.GrowthWitnessSearchParametrization
import P.Vojta.A.AtlasAssemblyMain
import P.Vojta.U.UniformBoundFromDiophantine
import P.Vojta.E.EncodingSizeBoundsForPolynomialCodes
import P.Vojta.C.CombinedConsequencesProof
import P.Vojta.D.DefinabilityClosureAssembly
import P.Vojta.D.DefinableLogicAssembly
import P.Vojta.D.DefinableFunctionsAssembly
import P.Vojta.C.CountableFinitenessAssembly
import P.Vojta.A.AlgebraicDependenceAssembly
import P.Vojta.B.BoundedIntegralityCertificates
import P.Vojta.H.HeightGapCertificate
import P.Vojta.V.ValuationMeansAndPositiveGrowth
import P.Vojta.A.AlgebraicityUnderBaseImageInclusion
import P.Vojta.S.SearchSpecificationAssembly
import P.Vojta.S.SearchTerminationArgument
import P.Vojta.H.HeightComparisonExcludesBadSystems
import P.Vojta.A.AnnihilatingPolynomialClosureRules
import P.Vojta.S.SupremumRatioClosure
import P.Vojta.L.LogarithmicRatioDefinability
import P.Vojta.A.AlgebraicModelsAndIntegralityAlternative
import P.Vojta.I.IntegralityLogHeightInequality
import P.Vojta.I.InterleavedCoordinateProjection
import P.Vojta.S.SpecializedPolynomialHeightBounds
import P.Vojta.S.SigmaRelationDefinability
import P.Vojta.D.DenominatorClearingEstimate
import P.Vojta.G.GlobalHeightReductionViaValuationAverages
import P.Vojta.P.PoleDegreeAxiomsAssembly
import P.Vojta.F.FrameAxiomsFromSupport
import P.Vojta.P.PlaneModelBoundsAssembly
import P.Vojta.P.PlaneCurveFactsAssembly
import P.Vojta.D.DegreeCompatibilityAssembly
import P.Vojta.D.DegreeCharacterizationAssembly
import P.Vojta.D.DefinableElementsAssembly
import P.Vojta.D.DefinableArithmeticAssembly
import P.Vojta.D.DefinablePlacesAssembly
import P.Vojta.P.PlaceQuantifierRules
import P.Vojta.B.BivariateCurvePolynomialEncoding
import P.Vojta.D.DefinableFrameAndMomentWitnesses
import P.Vojta.W.WeightedMonomialStatementAssembly
import P.Vojta.A.AdmissibleFrameExistence
import P.Vojta.P.PlaceEnumerationAssembly
import P.Vojta.C.ComplexLiftOfAlgebraicCurves
import P.Vojta.M.MatrixRatioClosureRules
import P.Vojta.R.RescalingWeightsAndLogHeightTerms
import P.Vojta.M.MatrixWeightDefinability
import P.Vojta.C.CurveInterpolationParameterAssembly
import P.Vojta.W.WideScaleLowerBoundParameters
import P.Vojta.S.SegmentOutputBoundsFromRigidity
import P.Vojta.B.BoundedApproximationAssembly
import P.Vojta.F.FactorialGrowthStatement
import P.Vojta.S.SmoothWitnessReductionForZeroSets
import P.Vojta.Q.QuadraticConstantBoundAssembly
import P.Vojta.R.ReductionUnitBoundAssembly
import P.Vojta.C.ComputableGrowthTransfer
import P.Vojta.L.LayeredCardinalityShiftChain
import P.Vojta.E.ErrorBoundShiftChain
import P.Vojta.C.ControlledApproximationOfAlgebraicPoints
import P.Vojta.W.WeightedIntegralBallBound
import P.Vojta.L.LogFactorialBoundAssembly
import P.Vojta.P.PeriodModelBoundAssembly
import P.Vojta.S.SummedConstantBoundAssembly
import P.Vojta.P.PlaceSumEstimateAssembly
import P.Vojta.C.CombinedErrorBudgetEstimate
import P.SurfaceInequalities.E.EffectiveIntegralEstimateAssembly
import P.SurfaceInequalities.E.EffectiveEstimatesFromIntegralBounds
import P.SurfaceInequalities.E.EffectiveFrameHeightAssembly
import P.SurfaceInequalities.E.EffectiveLocalWeightDegreeDifferences
import P.SurfaceInequalities.N.NonarchimedeanSpreadShiftProof
import P.SurfaceInequalities.G.GridPointHeightComparisonProof
import P.SurfaceInequalities.B.BmyHeightInequalityAssembly
import P.Vojta.G.GenusCeilingBound
import P.Vojta.L.LevelSevenSeventeenBounds
import P.SurfaceInequalities.C.ComputableDegreeAndLocalNormBounds

namespace ArithmeticCore.Vojta

theorem definability_and_height_statements : DefinabilityAndHeightStatements :=
  ⟨compactness_of_inputs, embedding_facts_hold, open_complement_criterion, parametrization_statement_holds, negationClosure_holds, uniform_bound_statement_holds, encoding_bounds_hold, combinedConsequences_holds, definability_closure_statement_holds, definable_logic_holds,
    definable_functions_statement_holds, countable_finiteness_statement_holds, algebraic_dependence_holds, certificate_properties_of_inputs, height_gap_certificate_holds, valuation_mean_conclusion_of_inputs, algebraic_independence_over_adjoin, search_spec_holds, search_termination_statement_holds, height_comparison_main,
    algebraic_rules_statement_holds, ratio_rules_statement_holds, log_ratio_rules_statement_holds, integrality_alternative, integrality_height_bound_of_inputs, search_bound_of_inputs, coefficientHeight_holds, sigma_relation_definability_holds, denominator_clearing,
    global_height_reduction, degree_axioms_hold, frame_axioms_statement_holds, plane_model_bounds_holds, plane_curve_facts_holds, degree_compatible_holds, degree_characterization_holds, definable_elements_statement_holds, definable_arithmetic_statement_holds, definable_places_holds,
    place_quantifiers_statement_holds, curve_rules_of_inputs, curve_model_interface_of_inputs, slopeBound_holds, frame_existence_statement_holds, place_enumeration_statement_holds, patch_state_of_algebraic_embedding, matrix_rules_statement_holds, log_height_combination, log_definable_terms, curve_interpolation_of_inputs,
    wide_scale_bound_of_inputs, segment_output_bound, bounded_approximation_holds, factorial_bound_statement_holds, smooth_witness_reduction, quadratic_constant_bound_holds, reduction_unit_bound_holds, computable_growth_bound_holds, layered_card_statement_holds,
    error_bound_statement_holds, controlled_approximation_holds, weighted_integral_bound_holds, log_factorial_bound_holds, period_model_bound_holds, summed_constant_bound_holds, place_sum_estimate, combined_error_bound_holds, effective_integral_bound,
    effective_frame_input, effective_frame_heights, effective_local_weight_degree_bound, nonarch_spread_shift_proof, grid_height_comparison_proof, bmy_height_inequality_assembly, genus_ceiling_bound_holds, level_parameter_statement_holds, effective_degree_and_local_bounds⟩

end ArithmeticCore.Vojta
