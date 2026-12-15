/- Reading edition
Proves the growth statement for powers of a finitely generated subspace, giving polynomial
dimension bounds of degree equal to the transcendence degree and frequent
tripling-doubling comparisons.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
import P.AdditionalResults.P.PolynomialGrowthOfSubmodulePowers
set_option autoImplicit false

namespace UniformBounds2.SubspacePowerGrowth

theorem polynomialGrowth_proof : UniformBounds2.PowerDimensionGrowth := fun _ _ _ _ _ _ U d h hd => ⟨exists_finrank_pow_le_poly_growth U d h hd, fun _ => (exists_finrank_pow_le_poly_growth U d h hd).elim fun _ w => frequently_triple_le w⟩

end UniformBounds2.SubspacePowerGrowth
