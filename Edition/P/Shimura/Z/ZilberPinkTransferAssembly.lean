/- Reading edition
Derives the real-symplectic transfer statement from the scalar-extended Lie embedding and
the Hermitian-lift statement. It does this by feeding the bundled auxiliary inputs into
the general transfer lemma.
-/

import P.Shimura.R.RealSymplecticTransferLemmas
import P.Shimura.S.SiegelCoordinateEmbeddingOfPeriodDomain

set_option autoImplicit false
namespace MixedShimura3.FinalAssembly
theorem transfer_of_domain_lifts (a : OptimalSubvarietyInputs) : ScalarExtendedLieEmbedding → DomainPointsHaveHermitianLifts → AutomorphismOrbitCompatibility := shift_invariant_of_le.transfer_of_lie_inputs a.G.f.hCoefficientNorm a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput a.l.hMFourth fun _ _ => S.exists_siegel_point_of_compatible_complex
end MixedShimura3.FinalAssembly
