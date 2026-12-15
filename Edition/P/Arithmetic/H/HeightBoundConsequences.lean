/- Reading edition
Combines two consequences of the sharp height bound with a consequence of the uniform
bound under the stated auxiliary hypotheses.
-/

module
public import P.Arithmetic.S.SingleDivisorPlaceRestrictionTransfer
public import P.Arithmetic.T.TruncatedSumSingleDivisorReduction
public import P.Arithmetic.S.SingleDivisorFamilySpecialization

@[expose] public section

namespace ArithmeticCore.Complete2
open MainInequalityConsequencesReduction

theorem height_bound_consequences : MainInequalityConsequencesReduction := fun _ hW hU hS =>
  ⟨fun h =>
    ⟨single_divisor_place_transfer hW hU hS h, truncated_bound_of_family_inequality hW hU hS h⟩,
    single_divisor_of_family_inequality⟩

end ArithmeticCore.Complete2
