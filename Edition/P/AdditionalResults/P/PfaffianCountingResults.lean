/- Reading edition
Assembles the differential algebra, flow, approximation, and counting results to obtain
nonsingular zero bounds and both forms of the integral coordinate counting bound.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianCountingProofFramework
import P.AdditionalResults.N.NormalizedFlowExistenceAndExit
import P.AdditionalResults.D.DifferentialAlgebraOfFunctionSpans
import P.AdditionalResults.P.PfaffianChainLengthReduction
import P.AdditionalResults.I.IteratedPfaffianZeroBounds
import P.AdditionalResults.P.PolynomialDependencePointCounting
import P.AdditionalResults.F.FlowTaylorDimensionReduction
import P.AdditionalResults.R.RegularizationOfIsolatedFiberZeros
import P.AdditionalResults.H.HypersurfaceFromMonomialApproximation
import P.AdditionalResults.I.InteriorDerivativeAndTaylorBounds
import P.AdditionalResults.I.IteratedLowRankApproximation
import P.AdditionalResults.P.PolynomialZeroCountByIndependence
import P.AdditionalResults.D.DeterminantCriterionForLinearDependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting.AlgIndependence

theorem preliminary_hypotheses : PfaffianCounting.PreliminaryHeightHypotheses :=
  { alg := PfaffianCounting.A.function_span_algebra
    exit := PfaffianCounting.X.normalized_flow_exit
    explicit_cardinality_bound_at_zero := PfaffianCounting.B.polynomial_zero_bound_of_algebra
    chain_length_step := PfaffianCounting.chain_reduction_of_algebra_and_exit
    zero_bound3 := PfaffianCounting.zero_bound_of_base_and_reduction
    lan := PfaffianCounting.L.interior_taylor_bounds
    step := PfaffianCounting.uniform_approximation_bound_of_estimates
    auxiliary_bound_of_function_estimate := PfaffianCounting.L.low_rank_approx_of_forward_step
    det := PfaffianCounting.B.linear_relation_of_approximation
    reg := PfaffianCounting.H.gram_determinant_and_generation_bounds
    hyp := PfaffianCounting.H.hypersurface_of_approx_and_det
    theta_of_torsion := PfaffianCounting.count_of_regularization_and_hypersurface
    left_independent_input_proof := PfaffianCounting.left_independent_input_proof2 }

theorem conditional_height_results : PfaffianCounting.HasZeroCountBound ∧ PfaffianCounting.SmallPointGapAndCounting ∧ PfaffianCounting.IntegerCoordinateZeroCountBound := PfaffianCounting.cases_of_input_bound preliminary_hypotheses

end PfaffianCounting.AlgIndependence
