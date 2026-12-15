/- Reading edition
Combines arithmetic, transcendence, dependence and root estimates into box estimates, then
derives quantitative inputs and a dual bound above two growth jumps.
-/

import P.Arithmetic.C.ComputabilityOfGrowthAmplification
import P.Arithmetic.Q.QuantitativeInputsAssembly
import P.Vojta.T.TopLevelAssemblyOfImportedInputs
import P.Vojta.A.AlgebraicSizeViaScaledEigenvalues
import P.Vojta.B.BoundedDependenceByPowerReduction
import P.Vojta.B.BoundedLinearSolutionsByMaximalMinors
import P.Vojta.T.TranscendenceBoundsByCoefficientExtraction
import P.Vojta.R.RelativeRelationsByPartialDifferentiation
import P.Vojta.D.DerivationSizeViaPolynomialRelations
import P.Vojta.L.LiftedCoordinateSizeBounds
import P.Vojta.I.IntegralBoundsViaAdjoinAndSubstitution
import P.Vojta.R.RegularSystemRelationExtraction
import P.Vojta.M.MonicRelationOverIndependentParameters
import P.Vojta.E.EffectiveNoetherNormalization
import P.Vojta.S.SpecialisationRelationsViaCoefficients
import P.Vojta.P.PolynomialDependenceViaFractionFields
import P.Vojta.M.MonicRootBoundsByFourierExtraction
import P.Vojta.P.PrimitiveGeneratorsBySeparatingEmbeddings
import P.Vojta.B.BaseFieldQuotientsViaIntegralScaling
import P.Vojta.Q.QuotientBoundsViaAlgebraicSpans
import P.Vojta.I.IteratedArithmeticBoundsForEvaluation
import P.Vojta.S.SpecializedPolynomialDerivativeStepsPart2
import P.Vojta.S.SpanCoordinatesViaSeparableEmbeddings
import P.Vojta.S.SpanBoundFromAuxiliaryEstimates
import P.Arithmetic.S.SharpDegreeWitnessByHeightTransfer
import P.Arithmetic.S.StageBetaBoundsByPolynomialSubstitution
import P.Arithmetic.H.HeightTransferByVariableElimination
import P.Arithmetic.W.WeightedEliminationByRemainderMatrices
import P.Arithmetic.L.LiftedBoundsForPolynomialRootRelations
import P.Arithmetic.C.CountingBoundedIntegerPolynomials
import P.Arithmetic.B.BoundedPseudoDivisionOfMonomials
import P.Arithmetic.E.ExtractBoundedUnivariateDependence

namespace ArithmeticCore.Effective.QuantitativeInputAssembly

open ArithmeticCore.V.Vojta

theorem box_estimates_of_three_lifts (G G' : ℕ → ℕ) (h : IteratedLift 3 G G') : Size2.BoxEstimates G' :=
  iterated_lift_main_assembly Size2.algebraic_arithmetic_bound_of_lift Size2.extended_size_bounds_of_iterated_lift Size2.uniform_power_four_mass_gap Size2.transcendence_bound_reduction Size2.relative_dependence_bound_of_lift Size2.monic_root_bound_of_lift
    Size2.base_quotient_bound_of_root_bound Size2.bounded_linear_solution_of_lift Size2.span_coordinate_bound_of_lift Size2.quot_bound_of_span_and_base_bounds Size2.grid_extension_of_vanishing Size2.finite_degree_steps_holds Size2.derivation_bound_of_relation_estimates
    Size2.specialisation_bound_of_relation Size2.polynomial_bound_of_lift Size2.base_homogeneous_lift_extraction Size2.coordinate_size_bounds_of_lift Size2.effective_noether_normalization Size2.exists_bounded_monic_relation
    Size2.integral_bound_of_span_and_norm Size2.primitive_generator_bound_of_lift G G' h

open ArithmeticCore.Specialization12 in
theorem jump_iterate_property : QuantitativeInputs := Specialization12.jump_iterate_property box_estimates_of_three_lifts Size2.effective_noether_normalization HeightUnderFieldExtension.growth_amplification_computable

open ArithmeticCore.FrobeniusProjectiveFiltration.Vojta in
theorem dual_core_package {G : ℕ → ℕ} (h : Good G) : HoldsAbove (jump2 (jump2 G)) sharpWitnessExists := by
  have de := h.holds_above_succ_of_lift 0 fun _ k => weighted_elimination_of_remainders bounded_monomial_pseudo_division _ _ k
  have no := h.holds_above_succ_of_lift 0 fun _ k => lifted_root_relation_bound _ _ k
  have hBase := h.holds_above_succ_of_lift 0 fun _ k => bounded_polynomial_count_of_lift _ _ k
  have tr := h.holds_above_succ_of_lift 1 fun _ k => height_transfer_of_elimination _ _ k (de.at h 1) (no.at h 1)
  have st := h.holds_above_succ_of_lift 1 fun _ k => stage_beta_coefficient_bound_reduction _ _ k (de.at h 1) (no.at h 1) (hBase.at h 1)
  exact h.jump2.holds_above_jump_of_iterated_lift fun _ k =>
    sharp_degree_witness_reduction exists_bounded_dependent_coordinate _ _ k ((tr.next h).at h.jump2 0) ((st.next h).at h.jump2 0)

end ArithmeticCore.Effective.QuantitativeInputAssembly
