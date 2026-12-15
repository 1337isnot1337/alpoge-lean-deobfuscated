/- Reading edition
Derives a common scheme bound from joint orthogonality and applies it separately to obtain
the preliminary and final finiteness statements.
-/

import P.SpecialSubvarieties.F.FinitenessStatementAssembly
import P.SpecialSubvarieties.F.FinitenessBranchAssemblyPart2
import P.SpecialSubvarieties.P.PolynomialSchemeBoundsFromOrthogonality

theorem FinitenessBranchBridge.both_finiteness_of_orthogonality : AnalyticNumberTheoryInputs.OrthogonalToBoth → PureShimura2.MainStatements ∧ PureShimura2.FinitenessConclusions := fun h =>
  ⟨ZilberPinkAssembly2.pre_finiteness_statement_holds (FinitenessBranchBridge.scheme_bound_of_orthogonality h), ZilberPinkAssembly2.finiteness_statement_holds (FinitenessBranchBridge.scheme_bound_of_orthogonality h)⟩
