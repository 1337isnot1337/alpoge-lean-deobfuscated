/- Reading edition
Packages the spread condition on a level frame and a real parameter as a predicate varying
over primes and ambient systems.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraints

@[expose] public section
namespace AuxiliaryTheory.CoordinateModels

def frameSpreadPredicate : ExponentVector := fun _ _ _ _ _ ζ κ => IsAdmissibleZeta ζ κ

end AuxiliaryTheory.CoordinateModels
