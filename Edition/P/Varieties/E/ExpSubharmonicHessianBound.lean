/- Reading edition
Shows that if exp∘w is subharmonic along a line with constant κ and w−ψ has a local
maximum, then κ is bounded by the Hessian of ψ there.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.S.SecondDerivativeAlongComplexLines
set_option autoImplicit false

namespace ProjectiveVarieties2

theorem exp_subharmonic_hessian_bound : ExplicitEstimateStatements → ExpSubharmonicHessianBound := fun _ _ _ _ _ v _ hψ m ⟨_, _, a, e, H⟩ => ComplexLineHessian.le_hessian_average_of_local_max hψ m v a e H

end ProjectiveVarieties2
