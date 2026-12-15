/- Reading edition
Derives a small point-count estimate from conditional preliminary hypotheses and then
combines it with analytic uniformization facts to prove the left-independent input
statement.
-/

import P.AdditionalResults.S.SmallPointGapAssembly
import P.AdditionalResults.F.FunctionChainDegreeAndZeroBounds
import P.Siegel.S.SiegelPointComplexStructure
import P.Siegel.S.SiegelSpaceActionWellDefined
import P.Siegel.S.SiegelDomainAnalyticity
import P.Siegel.A.AnalyticityOfExponentialSums
import P.Siegel.T.ThetaFunctionAnalyticity
import P.Siegel.T.ThetaGrowthBounds
import P.AdditionalResults.D.DuplicationHeightLowerBoundAssembly
import P.AdditionalResults.P.PrimeDecompositionViaRenaming
import P.AdditionalResults.F.FilteredKernelGenerators
import P.AdditionalResults.G.GaloisCompanionRemoval
import P.AdditionalResults.G.GaussianPointCountingDescent

set_option autoImplicit false
namespace GrowthBounds.C

theorem small_point_count_proof : EffectiveModularRelations.existsCountingInput :=
  have h := PfaffianCounting.AlgIndependence.preliminary_hypotheses
  EffectiveModularRelations.left_independent_input_proof2 h.alg (EffectiveModularRelations.removeGaloisCompanion_of_bounds h.alg h.reg) (EffectiveModularRelations.pfaffian_counting_of_inputs h.alg
    (h.hyp h.alg (h.auxiliary_bound_of_function_estimate h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (EffectiveModularRelations.boundedPrimeDecomposition_of_lifts EffectiveModularRelations.kernel_generators EffectiveModularRelations.effective_relation_via_algebraic_closure))

theorem left_independent_input_proof2 : SmallPointGapAndCounting :=
  assembly_of_inputs RegularZeroBounds.complex_degree_closure_rules small_point_count_proof (Siegel2.AnalyticUniformization.theta_growth_from_analytic (Siegel2.AnalyticUniformization.theta_analytic_from_exp_series Siegel2.AnalyticUniformization.exp_series_analyticity_proof))
    (Siegel2.AnalyticUniformization.siegel_analyticity_proof Siegel2.AnalyticUniformization.place_extension Siegel2.AnalyticUniformization.complex_structure_of_siegel_point Siegel2.AnalyticUniformization.siegel_action_properties)

end GrowthBounds.C
