/- Reading edition
Use the zero-free region and Frobenius prime estimates to get a common
bound for every scheme. Apply it to both finiteness statements.
-/

import P.SpecialSubvarieties.F.FinitenessStatementAssembly
import P.SpecialSubvarieties.F.FinitenessBranchAssemblyPart2
import P.SpecialSubvarieties.P.PolynomialSchemeBoundsFromOrthogonality

theorem FinitenessBranchBridge.both_finiteness_of_zeta_and_frobenius : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds → PureShimura2.MainStatements ∧ PureShimura2.FinitenessConclusions := fun h =>
  ⟨ZilberPinkAssembly2.pre_finiteness_statement_holds (FinitenessBranchBridge.scheme_bound_of_zeta_and_frobenius h), ZilberPinkAssembly2.finiteness_statement_holds (FinitenessBranchBridge.scheme_bound_of_zeta_and_frobenius h)⟩
