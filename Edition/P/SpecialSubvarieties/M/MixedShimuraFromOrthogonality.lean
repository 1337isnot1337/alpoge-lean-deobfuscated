/- Reading edition
Uses the height bridge to derive the mixed Shimura Zilber–Pink statement from the
hypothesis of orthogonality to both objects.
-/

import P.Shimura.M.MixedShimuraZilberPinkAssembly
import P.SpecialSubvarieties.P.PolynomialSchemeBoundsFromOrthogonality

theorem MixedShimura3.ZilberPinkAssembly.zilber_pink_of_orthogonal_to_both : AnalyticNumberTheoryInputs.OrthogonalToBoth → MixedShimura3.ZilberPink2 := fun h => MixedShimura3.ZilberPinkAssembly.zilber_pink_of_exists_parameter (FinitenessBranchBridge.exists_scheme_bound_of_orthogonality h)
