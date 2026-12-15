/- Reading edition
Combines complex uniformization and a geometric torsion product identity to obtain a
cyclotomic torsion action and apply the ensuing implication.
-/

module
public import P.Consequences.C.CyclotomicGaloisActionOnTorsion
public import P.Consequences.T.TorsionBasisChangeAndGaloisActionPart2

@[expose] public section

namespace ArithmeticResults

theorem consequence_of_cyclotomic_action (hUniformization4 : ComplexUniformization3) (hTorsionProd : GeometricTorsionProductIdentity) :
    GaloisDetCyclotomicCompatibility :=
  galois_action_of_cyclotomic_basis (exists_cyclotomic_torsion_action hUniformization4 hTorsionProd)

end ArithmeticResults
