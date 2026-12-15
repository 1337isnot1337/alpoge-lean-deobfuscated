/- Reading edition
Combines eight inputs to establish the growth condition at the twentieth iterate, then
assembles the hypotheses needed for the explicit coordinate bounds.
-/

import P.SpecialSubvarieties.C.CombinedHypothesesAssembly
import P.AdditionalResults.T.TowerAndAckermannComparisons
import P.SpecialSubvarieties.A.AckermannComparisonLemmas
import P.AdditionalResults.I.IteratedBoundsForLieCongruences
import P.AdditionalResults.T.ThetaCoordinateDerivatives
import P.AdditionalResults.D.DerivativeRankDistance
import P.AdditionalResults.C.ControlledAnalyticFunctions
import P.AdditionalResults.T.ThetaTailEstimates
import P.AdditionalResults.T.ThetaTailBoundAssembly
import P.AdditionalResults.T.ThetaAlgebraicityDegrees
import P.AdditionalResults.A.AlgebraicCutAssembly
import P.AdditionalResults.E.EquationTransferForThetaValues
import P.AdditionalResults.S.SmallPointCountAssembly

set_option autoImplicit false
namespace GrowthBounds
open Siegel2 ZilberPinkAssembly3

theorem growth_at_twentieth_iterate : unipotentGrowth :=
  G.main_theorem_of_inputs2 (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (lambda_bounds_hold ⟨⟩) (analytic_uniformization_step ⟨⟩) (torsion_values_of_inputs ⟨⟩) (uniformization_core_estimate ⟨⟩) (uniformization_final_estimate ⟨⟩)
    (frobenius_degree_input ⟨⟩)

theorem combined_hypotheses : J.CombinedHypotheses :=
  ⟨top J.mem_admissible_iff, growth_at_twentieth_iterate, P.tail_bound_proof J.profileMoment (E.controlled_toolkit J.profileMoment) E.theta_tail_estimate_proof, P.derivative_formula_proof, ThetaAlgebraicity.algebraic_degree_proof, P.weight_bound_proof, C.left_independent_input_proof2, lie_congruence_divisibility,
    Q.algebraic_cut_proof, Q.equation_transfer_proof (block_lie_products ⟨⟩) (aux_index_holds ⟨⟩) (binary_polynomial_input ⟨⟩) (defining_matrix_height_bound5 ⟨⟩) (lie_domain_algebraicity2 ⟨⟩) (galois_height_input ⟨⟩)
      (frobenius_degree_input ⟨⟩)⟩

theorem importedMixedShimuraEffectiveBound : CombinedExplicitBoundsForm := J.combine_explicit_coordinate_bounds combined_hypotheses

end GrowthBounds
