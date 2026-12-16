/- Reading edition
Combines eight conclusions into two groups of four under a common hypothesis, including a
finiteness statement in the first group.
-/

import P.SpecialSubvarieties.M.MixedShimuraConsequencesOfOrthogonality
import P.SpecialSubvarieties.F.FinitenessFromJointOrthogonality
import P.SpecialSubvarieties.A.AbelianVarietyFinitenessAssembly

theorem MixedShimura3.ZilberPinkAssembly.paired_results_of_combined_input : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds → (PureShimura2.ZilberPink2 ∧ PureShimura2.maximalAtypicalFinite ∧ PureShimura2.MainStatements ∧ PureShimura2.FinitenessConclusions) ∧
    MixedShimura3.ZilberPink2 ∧ MixedShimura3.graphZilberPink ∧ MixedShimura3.maximalAtypicalFinite ∧ MixedShimura3.heckeDenseIsWeaklySpecial := fun h =>
  ⟨⟨FinitenessBranchBridge.hEstimate13 h, AbelianFinitenessAssembly.special_closure_of_analytic_curve h, FinitenessBranchBridge.both_finiteness_of_zeta_and_frobenius h⟩, MixedShimura3.ZilberPinkAssembly.all_statements_of_zeta_and_frobenius h⟩
