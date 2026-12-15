/- Reading edition
Shows that a matrix sufficiently close to the identity over a valued field is scalar when
its power is scalar and the exponent has valuation one.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.U.UnipotentRootsOfScalars

set_option autoImplicit false
theorem ProjectiveVarieties2.D.scalar_of_scalar_pow_near_one : ProjectiveVarieties2.D.CoreHypotheses → ProjectiveVarieties2.D.congruentRootIsScalar := fun _ N e L _ O A c he _ => ProjectiveVarieties2.D.MainReduction7.exists_scalar_of_pow_eq_smul_one N e L O A c he
