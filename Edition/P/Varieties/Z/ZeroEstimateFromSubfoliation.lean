/- Reading edition
Proves a local combination system at a point where equations vanish and a Jacobian minor
is nonzero, using that injective-derivative analytic maps admit no nontrivial polynomial
relations on a ball.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.F.FormalLocalNormalFormsAndLifting

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem zero_estimate_of_subfoliation : LocalAlgebraicityStatement := fun _ _ _ _ G κ x h0 d =>
  ⟨DominatesNineAckIterates.exists_taylor_remainder_mem G κ x h0 fun z => d (((MvPolynomial.eval x).map_det _).trans z), DominatesNineAckIterates.exists_mul_mem_of_mem_sup_pow x⟩

end ProjectiveVarieties2
