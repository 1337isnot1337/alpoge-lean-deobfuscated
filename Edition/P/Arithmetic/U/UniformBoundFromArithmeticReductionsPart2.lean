/- Reading edition
Combines rule system exposure, number field reduction, factorization, algebraic estimates
and a power evaluation lower bound to establish the uniform statement.
-/

import P.Arithmetic.U.UniformHeightBoundsFromRuleExposurePart2
import P.Arithmetic.E.ExistenceOfRuleSystemGradeExposurePart2
import P.Arithmetic.I.IntegerVanishingReductionCompletionPart2
import P.Arithmetic.N.NumberFieldVanishingReductionAssemblyPart2
import P.Arithmetic.E.ExplicitHeightEliminationFactorizationPart2
import P.Arithmetic.H.HeightConductorBoundAssemblyPart2
import P.Arithmetic.H.HeightEliminationNullMembershipPart2

namespace ArithmeticCore

theorem importedStrengthenedLargeImageExplicitBound : StatementData.Uniform3 :=
  uniform_of_explicit_tower_bounds hRule ConstantTuple2.integer_vanishing_reduction number_field_vanishing_reduction F.factorization_statement2 A.null_membership_statement HeightElimination.exists_pow_eval_lower_bound

end ArithmeticCore
