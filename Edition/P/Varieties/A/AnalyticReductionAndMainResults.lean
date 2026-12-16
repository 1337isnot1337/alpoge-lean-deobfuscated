/- Reading edition
Assembles the analytic reduction consequences and combines explicit bounds with algebraic
and analytic inputs to prove the finiteness, Szpiro-type and log forms conclusions under
the matrix height hypothesis.
-/

import P.Varieties.I.ImplicationBundleInstances
import P.Varieties.A.AlgebraicOrLogFormsAlternative
import P.Varieties.L.LocalLogWeightEstimates
import P.Varieties.S.SimultaneousValuationBoundAssembly
import P.Varieties.A.AlgebraicOrIndependentLogForms
import P.Varieties.P.PolynomialGrowthRationality
import P.Hypersurfaces.S.SmoothHypersurfaceConclusions

namespace ProjectiveVarieties2

theorem analytic_component_inputs : ReductionImplications := ⟨local_consequence_of_neighborhoods, consequence_of_pointwise_extension, polynomial_growth_rationality, quantitative_companion_of_frames⟩

theorem main_statements_of_tracedHeight {a b : ℕ} (ha : 0 < a) (hm : ExistsInvariantFormMetric a b) : (EquivalentFormFiniteness a b ∧ Szpiro2 a b) ∧ AlgebraicOrIndependentLogForms a b :=
  main_results_of_explicit_bounds ha hm SmoothHypersurfaces2.algebraic_component_inputs SmoothHypersurfaces2.analytic_component_inputs SmoothHypersurfaces2.explicit_bounds_of_ingredients
    (ArithmeticCore.Hyperbolic2.hyperbolicity_proof_steps.paired_pointwise_condition SmoothHypersurfaces2.explicit_bounds_of_ingredients.pointwiseInput SmoothHypersurfaces2.explicit_bounds_of_ingredients.exists_local_sheets_of_covering)
    (SmoothHypersurfaces2.OperatorModel.schwarz_disk_bound_of_support_rules SmoothHypersurfaces2.OperatorModel.log_support_rules) equation_law_implications algebraic_component_inputs valuation_model_implications analytic_component_inputs

end ProjectiveVarieties2
