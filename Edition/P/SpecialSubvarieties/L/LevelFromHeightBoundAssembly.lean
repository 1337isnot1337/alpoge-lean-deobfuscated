/- Reading edition
Combines auxiliary inputs and global-section hypotheses to prove that the level needed for
a special subvariety is bounded polynomially by height and degree data.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.MixedShimura.P.PowerRelationsAndRootFields

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem level_from_height_bound : levelFromHeightBound :=
  L.level_from_height_bound (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) (mixed_arithmetic_ext ⟨⟩) (global_sections ⟨⟩) uniformThetaBounds_holds heightLieStatement_holds

end ZilberPink3.J
