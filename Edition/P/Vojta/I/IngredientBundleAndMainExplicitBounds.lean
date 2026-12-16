/- Reading edition
Defines the ingredient bundle of proved component statements and derives from it gadget
inputs, geometric base change consequences, and the combined explicit, degree difference
and local log norm bounds.
-/

import P.Vojta.C.CurveFrameRulesAndAssemblyStatements
import P.SurfaceInequalities.F.FinalFrameExistenceAssembly
import P.SurfaceInequalities.V.ValuationBoxEstimatesAssembly
import P.SurfaceInequalities.D.DegreeEstimateInputsCompleted
import P.SurfaceInequalities.L.LocalWeightedEstimatesAssembly
import P.SurfaceInequalities.F.FinalBoundFromChartReduction
import P.SurfaceInequalities.L.LocalMultiplicityDataAssembly
import P.SurfaceInequalities.I.IndexFromValuationBounds
import P.SurfaceInequalities.L.LocalReductionBoundProof
import P.SurfaceInequalities.S.SlopeStabilityAndDegreeGrowth
import P.SurfaceInequalities.V.ValuationCoreAssembly

namespace ArithmeticCore.Vojta
open BogomolovMiyaokaYauTheory ValuedFunctionFields

structure DefinabilityAndHeightStatements : Prop where
  compactness_of_inputs : CompactnessStatement
  embedding_facts_hold : EmbeddingFactsStatement
  open_complement_criterion : OpenComplementStatement
  parametrization_statement_holds : ParametrizationStatement
  negationClosure_holds : NegationClosureReduction
  uniform_bound_statement_holds : UniformBoundStatement2
  encoding_bounds_hold : CodeSizeBoundsStatement
  combinedConsequences_holds : ParameterWitnessOfInputs
  definability_closure_statement_holds : DefinabilityClosureStatement
  definable_logic_holds : DefinableLogicStatement
  definable_functions_statement_holds : DefinableFunctionsStatement
  countable_finiteness_statement_holds : CountableFinitenessStatement
  algebraic_dependence_holds : AlgebraicDependenceStatement
  certificate_properties_of_inputs : integralityAxiomsStatement
  height_gap_certificate_holds : heightGapCertificateStatement
  valuation_mean_conclusion_of_inputs : certificateHeightGapStatement
  algebraic_independence_over_adjoin : LevelDownwardClosedSubfieldStatement
  search_spec_holds : searchSpecStatement
  search_termination_statement_holds : searchTerminationStatement
  height_comparison_main : uniformSearchBoundStatement
  algebraic_rules_statement_holds : algebraicRulesStatement
  ratio_rules_statement_holds : ratioRulesStatement
  log_ratio_rules_statement_holds : logRatioRulesStatement
  integrality_alternative : EvenDominanceImplication
  integrality_height_bound_of_inputs : PairedHeightImplication
  search_bound_of_inputs : SourceHeightImplication
  coefficientHeight_holds : RootBoundsOfRationalPlacesAndData
  sigma_relation_definability_holds : AlgebraicMapImplication
  denominator_clearing : CommonDenominatorStep
  global_height_reduction : FirstMomentLowerBoundReduction
  degree_axioms_hold : DegreeAxiomsStatement
  frame_axioms_statement_holds : FrameAxiomsStatement
  plane_model_bounds_holds : PlaneModelBoundsStatement
  plane_curve_facts_holds : PlaneCurveFactsStatement
  degree_compatible_holds : DegreeCompatibleStatement
  degree_characterization_holds : minimalVectorStep
  definable_elements_statement_holds : DefinableElementsStatement
  definable_arithmetic_statement_holds : DefinableArithmeticStatement
  definable_places_holds : DefinablePlacesStatement
  place_quantifiers_statement_holds : PlaceQuantifiersStatement
  curve_rules_of_inputs : CurveFamiliesStatement
  curve_model_interface_of_inputs : curveRulesStatement
  slopeBound_holds : MainImplication2
  frame_existence_statement_holds : frameExistenceStatement
  place_enumeration_statement_holds : placeEnumerationStatement
  patch_state_of_algebraic_embedding : liftStep5
  matrix_rules_statement_holds : matrixRulesStatement
  log_height_combination : layoutRuleStatement
  log_definable_terms : gramRuleStatement
  curve_interpolation_of_inputs : curveInterpolationStatement
  wide_scale_bound_of_inputs : wideScaleStatement
  segment_output_bound : finalAssemblyStatement
  bounded_approximation_holds : BoundedApproximation
  factorial_bound_statement_holds : GaloisDescentReduction
  smooth_witness_reduction : SmoothWitnessReduction
  quadratic_constant_bound_holds : BadPlacesReduction
  reduction_unit_bound_holds : TangentHeightReduction
  computable_growth_bound_holds : ComputableTangentReduction
  layered_card_statement_holds : FieldFrameReduction
  error_bound_statement_holds : GaloisFrameReduction
  controlled_approximation_holds : ControlledApproximation2
  weighted_integral_bound_holds : PolynomialBallIntegral
  log_factorial_bound_holds : EvaluationVolumeReduction
  period_model_bound_holds : GrowthParameterReduction
  summed_constant_bound_holds : BranchAlternativeReduction
  place_sum_estimate : LatticeVolumeReduction
  combined_error_bound_holds : PluricanonicalVolumeReduction
  effective_integral_bound : EmbeddingMassReduction
  effective_frame_input : EvaluationSupReduction
  effective_frame_heights : FirstHeightReduction
  effective_local_weight_degree_bound : DegreeDifferenceReduction
  nonarch_spread_shift_proof : SpreadShiftReduction
  grid_height_comparison_proof : GridHeightReduction
  bmy_height_inequality_assembly : BmyInequalityReduction
  genus_ceiling_bound_holds : ExplicitConstantsReduction
  level_parameter_statement_holds : WideScaleReduction
  effective_degree_and_local_bounds : CombinedBoundsReduction

theorem DefinabilityAndHeightStatements.gadget_inputs_of_ingredients (h : DefinabilityAndHeightStatements) (t : AuxiliaryInputs) (o : AuxiliaryHypotheses) (u : CurveModuli.Dual) : EffectiveFormInputs :=
  have c := o.point_bound_inputs.saturated_of_lift_base
  have a := o.point_bound_inputs.degreeSub
  have p := o.place
  have ty := h.embedding_facts_hold t
  have co := h.compactness_of_inputs t ty
  have ou := h.open_complement_criterion t ty co
  have cm := h.negationClosure_holds t co ou (h.parametrization_statement_holds t ty ou)
  have hTermFact := h.uniform_bound_statement_holds t co cm
  have encodingBounds := h.encoding_bounds_hold t
  have li := h.combinedConsequences_holds t ty encodingBounds co cm hTermFact
  have al := h.definability_closure_statement_holds t encodingBounds cm
  have hTrInput := h.definable_logic_holds ty encodingBounds al
  have tr := h.definable_functions_statement_holds t hTrInput
  have pd := h.degree_axioms_hold c
  have hPdFact := h.frame_axioms_statement_holds c pd
  have planeModelBounds := h.plane_model_bounds_holds c pd
  have planeCurveFacts := h.plane_curve_facts_holds c hTrInput tr
  have re := h.degree_compatible_holds c pd planeModelBounds planeCurveFacts
  have hCurveStep := h.degree_characterization_holds c pd planeCurveFacts
  have kl := h.definable_arithmetic_statement_holds c hTrInput tr pd hPdFact planeModelBounds hCurveStep (h.definable_elements_statement_holds hTrInput tr pd planeModelBounds planeCurveFacts re)
  have hRatioInput := h.algebraic_rules_statement_holds hTrInput tr
  have ratioRules := h.ratio_rules_statement_holds hRatioInput
  have ce := h.certificate_properties_of_inputs t encodingBounds
  have hTermCm := h.search_spec_holds t cm
  have productFormula := CyclicGraphData.product_formula_axioms_holds o.val.init3 p
  have pb := h.integrality_alternative (HasDefinableGraph.valuation_domination_of_duality a u HasDefinableGraph.finset_sup_properties_hold o.term.area_mean_value_inequalities2)
    (HasDefinableGraph.is_integral_of_valuation_bounds (HasDefinableGraph.valuation_extension_exists3 o.point_bound_inputs.tail4 o.val.normalizedCoordinate2 o.val.poly) HasDefinableGraph.nonintegral_valuation_holds) ce
  have de := h.height_comparison_main t ty encodingBounds cm hTermFact ce (h.valuation_mean_conclusion_of_inputs c a ce) h.algebraic_independence_over_adjoin hTermCm
    (h.search_termination_statement_holds t ty li ce pb (h.height_gap_certificate_holds c a ce) hTermCm)
  have hMainBound := h.sigma_relation_definability_holds p (CyclicGraphData.height_tuple_le_card_mul p productFormula) hTrInput tr (h.algebraic_dependence_holds t encodingBounds li al hTrInput tr) (h.coefficientHeight_holds p productFormula)
  ⟨hTrInput, tr, h.countable_finiteness_statement_holds t encodingBounds li al hTrInput, pd, hPdFact, planeModelBounds, planeCurveFacts, kl, h.place_quantifiers_statement_holds c hTrInput tr pd hPdFact planeModelBounds kl (h.definable_places_holds c hTrInput tr pd hPdFact re hCurveStep kl),
    h.curve_rules_of_inputs hTrInput tr planeCurveFacts, hRatioInput, ratioRules, h.log_ratio_rules_statement_holds hRatioInput ratioRules, hMainBound, h.denominator_clearing p (HasDefinableGraph.algebraic_root_valuation_bound p) hRatioInput hMainBound,
    h.global_height_reduction a p productFormula hTrInput tr hRatioInput (h.search_bound_of_inputs p al hTrInput tr de ce (h.integrality_height_bound_of_inputs p productFormula ce)) hMainBound⟩

open CyclicGraphData in
theorem DefinabilityAndHeightStatements.auxiliary_conclusions (h : DefinabilityAndHeightStatements) (o : AuxiliaryHypotheses) (n : EffectiveFormInputs) (l : Loc.AuxiliaryInputs) (f : GlobalBoundOfLocalDrop) :
    UniformWideScaleBound ∧ ActiveKeysBounded.SegmentOutputBound2 :=
  have c := o.point_bound_inputs.saturated_of_lift_base
  have wo := h.curve_model_interface_of_inputs o n
  have hOrderFact := h.slopeBound_holds o n
  have en := h.place_enumeration_statement_holds o n
  have li := h.patch_state_of_algebraic_embedding o
  have mm := h.matrix_rules_statement_holds n.alg n.mon
  have st := h.curve_interpolation_of_inputs o n wo hOrderFact (h.frame_existence_statement_holds o n wo li) en li mm.1 mm.2
  ⟨h.level_parameter_statement_holds (h.genus_ceiling_bound_holds l) (exists_finite_level o.term o.extendByZero8 (exists_finite_coeff_parametrisation c o.val.exists_order_set_card_eq_finrank)
      (offdiag_height_bound_of_box_estimates o.term (log_ratio_definability_holds o.term)) (branch_estimate_of_jet_index c o.val.exists_order_set_card_eq_finrank o.term.augmentedJacobian4)) st
      (h.wide_scale_bound_of_inputs o n (Loc.weighted_local_estimates_of_inputs l) f wo hOrderFact en li (h.log_height_combination n.alg n.mon n.trop mm.1 mm.2)),
    h.segment_output_bound o n (Loc.weighted_local_estimates_of_inputs l).2.1 (ActiveKeysBounded.bmy_inequality_of_norm_comparable o.point_bound_inputs o.orderData2) (ActiveKeysBounded.wronskian_criterion_of_curve_laws c) (ActiveKeysBounded.index l) wo hOrderFact en li
      (h.log_definable_terms n.alg n.mon n.trop mm.1 mm.2) st⟩

open TangentFrame in
theorem DefinabilityAndHeightStatements.hProjBound (h : DefinabilityAndHeightStatements) (g : HodgeIndexProperty.ArithmeticPrerequisites) (sp : HasBoundedFibers.BoxEstimates) (s : EquivariantFiltrationPair.DualisingSmoothnessCriterion) (f : ReductionIndexSupportAndVanishing)
    (pl : PlaneModelHeightBound) (d : TangentVectorsWithPadicIntegrality) (a : UniformWideScaleBound) (mv : ActiveKeysBounded.SegmentOutputBound2) :
    CombinedExplicitBoundsForm ∧ EffectiveDegreeDifferenceBounds ∧ EffectiveLocalLogNormBound :=
  have p := g.place
  have v := g.val
  have k := g.valuationData3
  have m := curve_facts_of_place_facts p
  have sl := h.factorial_bound_statement_holds p
  have hSlFact := h.quadratic_constant_bound_holds p sl
  have pi := h.weighted_integral_bound_holds v k.form k.eq
  have lo := h.effective_frame_input g (h.effective_integral_bound g)
  have hDone := (HodgeIndexProperty.done g).1
  have ce := h.period_model_bound_holds p v k.form
    (spread_assembly_holds v m.pole (reduction_from_root_bound p v (restricted_stabilizer_holds v)) (weight_normalized_restriction_bound v k.form) (fixed_generator_facts_holds p g.rat))
    (good_generator_growth_of_inputs p k.form (extension_valuation_bound_of_box_estimates v) (sector_bound_holds v (restricted_stabilizer_holds v)) (wronskian_criterion_holds v) (valuation_bound_of_box_estimates v))
    (basis_refinement_of_inputs v g.rat k.form (unipotent_change_preserves_holds v)) (h.bounded_approximation_holds p)
  have hFormBound := h.combined_error_bound_holds p k.form (h.controlled_approximation_holds (h.error_bound_statement_holds p sl (h.layered_card_statement_holds d)) h.smooth_witness_reduction m.coords)
    (h.place_sum_estimate p m k.form (branch_data_of_place_facts p) (weight_function_budget_holds p (weighted_finite_place_sum_bound p)) (h.reduction_unit_bound_holds p m hSlFact)
      (h.log_factorial_bound_holds p k g.branchEstimate pi) (h.summed_constant_bound_holds p m hSlFact ce)) a
  h.effective_degree_and_local_bounds f (BoundedTensorSublattice.done g.scheme_inputs_hold g.saturated_of_lift_base s)
    (h.effective_local_weight_degree_bound g (Scheme.local_multiplicity_data_holds g.scheme_inputs_hold g.saturated_of_lift_base) hDone (h.effective_frame_heights g lo) pl hFormBound)
    (h.bmy_height_inequality_assembly g hDone (ActiveKeysBounded.local_reduction_bound_proof g.scheme_inputs_hold g.saturated_of_lift_base s) pl mv (h.nonarch_spread_shift_proof g) (h.grid_height_comparison_proof g sp pi lo))

end ArithmeticCore.Vojta
