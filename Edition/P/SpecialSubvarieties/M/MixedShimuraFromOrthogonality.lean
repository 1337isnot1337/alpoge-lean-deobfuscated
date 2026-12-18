/- Reading edition
Derive the mixed Shimura Zilber–Pink result from a uniform zero-free region
for Dedekind zeta functions and a polynomial bound for Frobenius primes.
-/

import P.Shimura.M.MixedShimuraZilberPinkAssembly
import P.SpecialSubvarieties.P.PolynomialSchemeBoundsFromOrthogonality

theorem MixedShimura3.ZilberPinkAssembly.zilber_pink_of_zeta_and_frobenius : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds → MixedShimura3.ZilberPink2 := fun h => MixedShimura3.ZilberPinkAssembly.zilber_pink_of_exists_parameter (FinitenessBranchBridge.exists_scheme_bound_of_zeta_and_frobenius h)
