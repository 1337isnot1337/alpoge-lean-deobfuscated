/- Reading edition
Obtains a positive reduction constant with explicitly bounded reciprocal such that every
Siegel point has a group translate satisfying the prescribed condition.
-/

import P.MixedShimura.E.EffectiveReductionStepStatements
import P.Siegel.S.SiegelReducedCoordinateBounds
import P.SpecialSubvarieties.E.ExplicitTowerConstantBounds
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Siegel2
theorem exists_uniform_reduction_constant : UniformSiegelReductionBound := fun g R₀ hR hg => by
  have := N.siegelConstant_pos g
  refine ⟨1 / N.reduce2 g, ?_, by positivity, fun τ h => (N.exists_reduced_translate τ h).imp fun _ => N.reduced_coordinate_bound⟩
  rw [one_div, inv_inv]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (GrowthBounds.G.eight_mul_le_E_one hR hg)
end MixedShimura2.PointedDifferentialAlgebra
