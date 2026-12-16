/- Reading edition
Apply the mixed Shimura results to the same two analytic inputs, a
uniform zero-free region and polynomially bounded Frobenius primes.
-/

import P.Shimura.M.MixedShimuraConclusionsAndCases
import P.SpecialSubvarieties.M.MixedShimuraFromOrthogonality

theorem MixedShimura3.ZilberPinkAssembly.all_statements_of_zeta_and_frobenius : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds → MixedShimura3.ZilberPink2 ∧ MixedShimura3.graphZilberPink ∧ MixedShimura3.maximalAtypicalFinite ∧ MixedShimura3.heckeDenseIsWeaklySpecial := fun h => MixedShimura3.ZilberPinkAssembly.direct_shared_and_terminal_of_zp (FinitenessBranchBridge.exists_scheme_bound_of_zeta_and_frobenius h)
