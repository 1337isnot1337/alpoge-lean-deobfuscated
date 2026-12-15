/- Reading edition
Combines a divisibility hypothesis with the respective additional inputs to establish the
combined bounds and the secondary bound.
-/

module
public import P.Consequences.I.InvariantSizeRootAndConductorBounds
public import P.Consequences.S.SizeRootMonotonicityAndDegreeAssembly

public section

namespace ArithmeticResults

theorem combined_bounds_of_divisibility (hdvd : RadicalDividesConductor) (hBounds10 : TamagawaDivisorBound) :
    AbcCurveSizeBounds :=
  conductor_bound_of_abc_and_divisibility hdvd hBounds10

theorem secondary_bound_of_divisibility (hdvd : RadicalDividesConductor) (hDvd8 : ConductorDividesRadical) :
    ModularParametrizationBound :=
  modular_degree_size_root_assembly hdvd hDvd8

end ArithmeticResults
