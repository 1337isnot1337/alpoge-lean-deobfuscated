/- Reading edition
Defines frameSpreadPredicate of type PrimePowerPredicate by ignoring the first
five arguments and evaluating IsAdmissibleZeta ζ κ on the last two arguments.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraints

@[expose] public section
namespace AuxiliaryTheory.CoordinateModels

def frameSpreadPredicate : PrimePowerPredicate := fun _ _ _ _ _ ζ κ => IsAdmissibleZeta ζ κ

end AuxiliaryTheory.CoordinateModels
