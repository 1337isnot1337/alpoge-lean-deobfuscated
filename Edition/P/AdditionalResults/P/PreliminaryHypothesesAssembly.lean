/- Reading edition
Assembles the preliminary height hypotheses from a comparison input together with many
established lemmas, then extracts domain, chart, cube size and optimal loci bounds from
them.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianCountingResults
import P.AdditionalResults.J.JInvariantQExpansionBounds
import P.AdditionalResults.C.CMDiscriminantAndIsogenyBounds
import P.AdditionalResults.I.IsogenyMatrixEntryBound
import P.AdditionalResults.U.UnconditionalModularCountingResults
import P.AdditionalResults.D.DuplicationHeightLowerBoundAssembly
import P.AdditionalResults.P.PrimeFamilyBoundFromSeparators
import P.AdditionalResults.R.RationalImageFromPropagation
import P.AdditionalResults.J.JacobianPowerRatioBasisAssembly
import P.AdditionalResults.C.CountableFieldsAndModularBases
import P.AdditionalResults.B.BaseChangeOfPrimeIdeals
import P.AdditionalResults.G.GaloisCompanionRemoval
import P.AdditionalResults.G.GaussianPointCountingDescent
import P.AdditionalResults.P.PolynomialEncodingOfModularConstraints
import P.AdditionalResults.O.OptimalLociBoundAssembly
import P.AdditionalResults.S.SlotDegreeTowerArithmetic
import P.AdditionalResults.E.EisensteinJacobianNondegeneracy
import P.AdditionalResults.A.AccumulationPointCounting
import P.AdditionalResults.I.InductiveCoreForModularRelations
import P.AdditionalResults.U.UltrafilterGenericPointDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.AlgIndependence

theorem preliminary_hypotheses_of_comparison (wz : BoundedDifferentialLift → RationalImageAndCanonicalHeightBound → LogarithmExistence → ExistsFrobFrameOperator → boundedThetaComparisonData) : PreliminaryHeightHypotheses :=
  ⟨kernel_generators, effective_relation_via_algebraic_closure, boundedGenericLift_of_kernel_generators, derivation_from_bounded_relations, boundedSectionSpan_of_derivation, boundedDifferentialLift_of_generic, analyticRelationPropagation_holds, rationalImageBound_of_propagation, effective_relation_of_inputs, modular_polynomial_exists, wz,
    C.optimalLociStatement_of_inputs C.columnTransfer_holds, boundedPrimeDecomposition_of_lifts, removeGaloisCompanion_of_bounds, pfaffian_counting_of_inputs, left_independent_input_proof2, cube_size_bound_of_counting_input, theta_torsion_bounds_hold, modular_data_of_accumulation_inputs, anticommutators_of_isogeny_and_heights,
    core_true_of_inputs, core_false_of_core_true, modular_relation_of_core_false, primeFamilyBound_of_decomposition, cm_level_bounds_of_heights, effective_relations_assembly, effectiveOptimalLoci_of_bound⟩

theorem bounds_of_preliminary_hypotheses (l : PreliminaryHeightHypotheses) : EffectiveDomainAndChartBounds ∧ auxiliaryStatement2 ∧ effectiveOptimalLociBound :=
  have h := PfaffianCounting.AlgIndependence.preliminary_hypotheses
  ⟨(cases_of_input_bound l).1, (cases_of_input_bound l).2 h.alg h.reg (h.hyp h.alg (h.auxiliary_bound_of_function_estimate h.alg (h.step h.alg h.exit h.lan)) h.det h.reg)
    EffectiveZilberPink.K.AlgIndependence.isogeny_arithmetic_facts_spec EffectiveZilberPink.isogeny_entry_bound_holds (EffectiveZilberPink.cm_height_bounds_proof (EffectiveZilberPink.standard_interpretation_holds ModularFiniteness.Z.ramanujan_identities_hold))⟩

end EffectiveModularRelations.AlgIndependence
