/- Reading edition
Combines four component results to show that a prime polynomial cutting out an algebraic
relation ideal avoids the Jacobian minor condition.
-/

module
public import P.AbelianHeights.J.JacobianMinorAssembly
public import P.AbelianHeights.L.LocalUniformizerAtHeightOnePrime
public import P.AbelianHeights.N.NonsingularMinorFromKernelRank
public import P.AbelianHeights.P.PrimePolynomialPartialDerivative

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem primeAvoidsJacobianMinor_holds : primeAvoidsJacobianMinor :=
  primeAvoidsJacobianMinor.prime_avoids_jacobian_minor_of_parts primeAvoidsJacobianMinor.local_uniformizer_exists primeAvoidsJacobianMinor.nonvanishing_minor_exists
    primeAvoidsJacobianMinor.prime_not_dvd_some_pderiv

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
