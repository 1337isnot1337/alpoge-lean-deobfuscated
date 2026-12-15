/- Reading edition
Combines regular Witt ideal membership with a diagonal coordinate derivative identity and
an additional input to derive generic lifting from regular lifting.
-/

module
public import P.Vojta.W.WittComponentDerivativeFormulaPart2
public import P.Vojta.W.WittPolynomialIdealMembershipDescentPart2
public import P.Vojta.W.WittEliminationDescentPart2

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

theorem generic_lifting_from_regular : GenericApproximationFromWittApproximation :=
  generic_lifting_reduction_holds witt_family_coordinate_statement_holds witt_lift_statement_holds

end ArithmeticCore.V.FourPointHypotheses
