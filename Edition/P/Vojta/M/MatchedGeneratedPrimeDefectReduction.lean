/- Reading edition
Combines results on matched generated prime defects to transfer a bound across a forward
growth step under three additional hypotheses.
-/

module
public import P.Arithmetic.D.DerivationRelationAssembly
public import P.Arithmetic.I.ImplicitDifferentiationAtSimpleRoots
public import P.Arithmetic.G.GenericRootVanishingSpecialization
public import P.Arithmetic.S.SpanningDirectionsFromDualDerivations
public import P.Arithmetic.D.DerivationTangencyUnderSpecialization
public import P.Arithmetic.I.IntegralityOverFinitelyGeneratedFields

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

theorem matched_generated_forward_reduction : genericGeneratorsFromIntegralEquation :=
  ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.derivation_relations_of_components ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.derivation_eval_eq_residue_ratio
    ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.generic_root_vanishing_transfer ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.spanning_of_dual_derivations
    ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.derivation_tangency_of_components ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.integrality_over_finitely_generated

end ArithmeticCore.V.FourPointHypotheses
