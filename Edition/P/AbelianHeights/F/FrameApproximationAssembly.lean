/- Reading edition
Combines several component statements to prove that frames can be approximated by a new
place and constant shifts scaled by a small constant, with finitely many elements
approximated by constants.
-/

module
public import P.AbelianHeights.I.IntegralPolynomialSpecialization
public import P.AbelianHeights.S.SpecializationOfIntegralPoints
public import P.AbelianHeights.H.HenselRootApproximationProof

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Dual

public theorem frame_approximation_holds : localLiftAuxStep :=
  IntegralSpecialization.integral_specialization_of_lifts IntegralSpecialization.integral_point_specialization_holds IntegralSpecialization.hensel_root_approximation_holds

end ArithmeticCore.AbelianHeights2.Dual
