/- Reading edition
Derives the mixed Shimura Zilber–Pink statement together with the direct, shared, and
terminal statements from orthogonality to both objects.
-/

import P.Shimura.M.MixedShimuraConclusionsAndCases
import P.SpecialSubvarieties.M.MixedShimuraFromOrthogonality

theorem MixedShimura3.ZilberPinkAssembly.all_statements_of_orthogonal_to_both : AnalyticNumberTheoryInputs.OrthogonalToBoth → MixedShimura3.ZilberPink2 ∧ MixedShimura3.graphZilberPink ∧ MixedShimura3.maximalAtypicalFinite ∧ MixedShimura3.heckeDenseIsWeaklySpecial := fun h => MixedShimura3.ZilberPinkAssembly.direct_shared_and_terminal_of_zp (FinitenessBranchBridge.exists_scheme_bound_of_orthogonality h)
