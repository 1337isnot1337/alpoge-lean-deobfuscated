/- Reading edition
Derives two auxiliary index bound statements, one from a single hypothesis and the other
by combining a pair of hypotheses.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.SpecialPoints.E.EigenvalueAndValuationSpecialization

set_option autoImplicit false
namespace PureShimuraBounds2.heightSubmodule.IndexBound

theorem index_bound_of_single_input (hRelation30 : K.boundedSubspaceSpanning) : SimultaneousDiagonalization := norm_charpoly_root_le hRelation30
theorem index_bound_of_paired_inputs (adjugateTracePairing : K.valuationEquivalenceExtension) (v1 : K.UniformBoundStatement) : vanishingSurvivesValuationStatement := fun _ _ _ _ _ => valuation_lt_one_of_algebraic_vanishing adjugateTracePairing v1

end PureShimuraBounds2.heightSubmodule.IndexBound
