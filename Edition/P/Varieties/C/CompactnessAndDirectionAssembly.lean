/- Reading edition
Combines explicit bounds, analytic and algebraic component inputs to obtain compactness
consequences, then uses them with Schwarz disk bounds to establish that all required
directions are included.
-/

import P.Varieties.A.AnalyticReductionAndMainResults
import P.Varieties.D.DirectionsIncludedBundle

namespace ProjectiveVarieties2

theorem compactness_consequences : SmoothHypersurfaces2.ValuationLogChartInputs ∧ SimultaneousValuationBound :=
  have z := SmoothHypersurfaces2.explicit_bounds_of_ingredients
  have y := SmoothHypersurfaces2.analytic_component_inputs
  have f := SmoothHypersurfaces2.algebraic_component_inputs
  have ev := y.right_terminal_step z.exists_local_sheets_of_covering z.pointwiseInput z.slopeOneCover z.right_terminal_condition f.latticeInput
  have be := y.below z.pointwise_conclusion z.terminal_consequence (y.independence z.penultimate_consequence)
  ⟨⟨y.first_component z.compactness, y.valuationResult z.uniformizer_step,
    y.frameHeightBound z.projective_height_bound (y.reg z.evaluation f.latticeInput) y.boundaryHeightBound, y.preservingFields z.smoothModelMonomial f.latticeInput,
    y.companionInput z.noetherNormalization z.common_pointwise_consequence ev (y.logWeightEstimates z.base20) be y.uniform_bounds_of_system_bounds⟩,
    analytic_component_inputs.companionInput z.noetherNormalization z.common_pointwise_consequence ev (analytic_component_inputs.logWeightEstimates z.base20) be y.uniform_bounds_of_system_bounds⟩

theorem to_combined_input : DirectionsIncluded := directions_included_of_inputs SmoothHypersurfaces2.algebraic_component_inputs compactness_consequences.1 (SmoothHypersurfaces2.OperatorModel.schwarz_disk_bound_of_support_rules SmoothHypersurfaces2.OperatorModel.log_support_rules) compactness_consequences.2 equation_law_implications algebraic_component_inputs valuation_model_implications

end ProjectiveVarieties2
