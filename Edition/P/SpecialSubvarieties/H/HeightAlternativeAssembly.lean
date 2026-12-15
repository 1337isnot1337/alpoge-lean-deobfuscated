/- Reading edition
Proves the height alternative from estimates by combining imported inputs, uniform theta
bounds and the level eight distance bundle.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.MixedShimura.A.AdjointSeparationHeightAlternative

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem admissible_of_index : HeightAlternativeFromEstimates :=
  MixedShimura2.Special2.adjoint_separation_assembly (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) (special_base_input ⟨⟩) (global_sections ⟨⟩) uniformThetaBounds_holds hDist8_2.alg hDist8_2.hSpecialParam

end ZilberPink3.J
