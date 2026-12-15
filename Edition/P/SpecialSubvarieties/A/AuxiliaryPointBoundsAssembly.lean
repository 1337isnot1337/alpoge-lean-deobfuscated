/- Reading edition
Combines several auxiliary input hypotheses, including global sections and an algebraic
distance bound, to establish the packaged statement giving point bounds from auxiliary
inputs.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.SpecialSubvarieties.P.PointBoundsFromAuxiliaryInputs

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem exists_galois_lift : PointBoundsFromAuxiliaryInputs := P.point_bounds_of_auxiliary_inputs
  ⟨optimal_assembled_bundle ⟨⟩, optimal_lie_block_assembly ⟨⟩, optimal_polynomial_relation_input ⟨⟩, optimal_component_count ⟨⟩, optimal_orbit_size_bound ⟨⟩, global_sections ⟨⟩, uniformThetaBounds_holds, hDist9_2.alg,
    fun g M l r 𝔮 𝔟 hQProp hBProp a a' s h1 h2 h3 => (hDist9_2.pair g M l r 𝔮 𝔟 hQProp hBProp a a' s h1 h2 h3).1⟩

end ZilberPink3.J
