/- Reading edition
Defines the mixed transfer statement as an implication from an auxiliary hypothesis to a
target conclusion whose precise content depends on externally defined predicates.
-/

import P.MixedShimura.H.HypothesisBundlesAndAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def MixedTransferStatement : Prop := ThetaWellDefinednessAndFiniteness everyAtom → JacobiOptimalityStatement

end MixedShimura2.ProjectiveTransfer
