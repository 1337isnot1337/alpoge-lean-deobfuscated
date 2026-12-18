/- Reading edition
Assembles the abc reduction bundle, abc input, uniform bound inputs and height estimates
to obtain log tensors under potential good reduction and projective ideal log tensor
existence.
-/

import P.Varieties.C.CompactnessAndDirectionAssembly
import P.Varieties.H.HeightEstimateInputsInstance
import P.Varieties.S.SmoothChartCoverExistence
import P.Varieties.E.EffectiveDerivationBoundsAssembly
import P.Varieties.E.ExpSubharmonicHessianBound
import P.Varieties.M.MeanValueBoundOffHypersurface
import P.Varieties.W.WeightedL2HolomorphicEstimates
import P.Varieties.N.NormalFamilyCompactness
import P.Varieties.A.AbcLogWeightBounds
import P.Varieties.P.PeriodFunctionSectionBounds
import P.Varieties.G.GeometricBaseChangeViaPeriods
import P.Varieties.W.WeightedAnalyticRationality
import P.Varieties.R.ReductionChainAssembly
import P.AdditionalResults.U.UniformBoundsPrerequisiteAssembly

open ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2

theorem abc_reduction_laws : AbcReductionSteps where
  resolve := smooth_chart_cover_exists
  baseData3 := effective_derivation_bounds
  ofAbc := exp_subharmonic_hessian_bound
  ofJacobianPower := mean_value_bound_off_hypersurface
  firstOfAbc := target_of_conjecture_inputs
  secondOfAbc := normal_family_compactness
  combineInputs4 := log_weight_bound_of_abc
  ofCombinedBound := period_bound_of_inputs
  finalOfAbc := period_parametrization_of_estimates
  assemble5 := weighted_analytic_rationality

theorem abc_conjecture_holds : ExplicitEstimateStatements :=
  have z := SmoothHypersurfaces2.explicit_bounds_of_ingredients
  have s := hyperbolicity_proof_steps
  have hBaseExpansion := s.baseConsequence z.base20
  have hMollify := s.convolve hBaseExpansion
  ⟨z, hBaseExpansion, s.independentInput2, s.intermediate_condition z.base20 z.pointwiseInput hMollify (s.auxiliary_consequence z.base20 (s.combined_auxiliary_condition z.base20
    (s.baseWithAuxiliary z.base20 s.auxiliaryInput2) (s.pointwiseConsequence2 z.pointwiseInput hMollify))), s.baseComparison z.base20,
    s.pointwise z.pointwiseInput z.exists_local_sheets_of_covering, s.paired_pointwise_condition z.pointwiseInput z.exists_local_sheets_of_covering,
    SmoothHypersurfaces2.analytic_component_inputs.right_terminal_step z.exists_local_sheets_of_covering z.pointwiseInput z.slopeOneCover z.right_terminal_condition SmoothHypersurfaces2.algebraic_component_inputs.latticeInput⟩

theorem uniform_bound_inputs_holds : UniformBoundInputs :=
  ⟨UniformBounds2.Top.analytic_frame_coordinates2, UniformBounds2.Top.jacobian_bound_or_adapted_basis, UniformBounds2.Top.adapted_basis_properties, UniformBounds2.Top.local_jacobian_bound_properties, UniformBounds2.Top.relation_condition3, UniformBounds2.Top.bounded_common_field_extension,
    UniformBounds2.Top.twisted_tensor_addition_and_spans, UniformBounds2.Top.tensor_power_consequence, UniformBounds2.Top.jacobian_bound_at_all_valuations, UniformBounds2.Top.rank_embeddings_from_sampling2, UniformBounds2.Top.component_condition_of_filtration⟩

theorem main_results2 : logTensorOfPotentialGoodReduction ∧ projectiveIdealLogTensorExistence := log_tensor_results_of_abc to_combined_input uniform_bound_inputs_holds height_estimates_input hWitness abc_conjecture_holds abc_reduction_laws

theorem projective_ideal_log_tensor_existence_holds : projectiveIdealLogTensorExistence := main_results2.2

end ProjectiveVarieties2
