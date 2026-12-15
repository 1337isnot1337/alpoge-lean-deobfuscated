/- Reading edition
Instantiates the finiteness of Lie models with given discriminant and the ℓ-adic rational
approximation interface using the structure transport results.
-/

import P.PureShimura.R.ReductionInterfacesForLieGaloisBounds
import P.PureShimura.F.FinitenessOfLieModelsByDiscriminant

set_option autoImplicit false
namespace PureShimura2.baseMultiplicity.C

theorem finiteLatticeClasses_of_inputs (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) : FiniteLatticeClassesStatement := specialization4 gatherAt routing_lower_bound mulVec_eq_zero_of_det_ne_zero hFrame7

theorem latticeReduction_holds : LatticeReductionStatement := fun ℓ _ D g a => by
  obtain ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, h5, hFrameSpec⟩ := exists_rational_approximant ℓ D.mem g a.1 a.2
  exact ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, fun i k => (h5 i k).trans_eq (by simp), fun i k => (hFrameSpec i k).trans_eq (by simp)⟩

end PureShimura2.baseMultiplicity.C
