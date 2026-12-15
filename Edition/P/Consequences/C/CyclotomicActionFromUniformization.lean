/- Reading edition
Combines complex uniformization and the geometric torsion product identity to obtain a
cyclotomic torsion basis and deduce the determinant formula for Galois action.
-/

module
public import P.Consequences.C.CyclotomicGaloisActionOnTorsion
public import P.Consequences.G.GaloisActionOnTorsionBases

@[expose] public section

namespace ArithmeticResults

theorem consequence_of_cyclotomic_action (hUniformization4 : ComplexUniformization3) (hTorsionProd : GeometricTorsionProductIdentity) :
    GaloisDeterminantCyclotomic :=
  of_torsion_basis_galois_decomposition (exists_cyclotomic_torsion_action hUniformization4 hTorsionProd)

end ArithmeticResults
