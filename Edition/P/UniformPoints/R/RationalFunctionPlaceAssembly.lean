/- Reading edition
Proves the corresponding framework statement directly from the extension of surjective
local valuation ring homomorphisms to rational function fields.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.R.RationalFunctionPlaceExtension
set_option autoImplicit false

namespace UniformPoints2.DiscreteValuationDerivation.C

theorem ratFunc_extension_statement : UniformPoints2.C.RationalFunctionResidueExtension := fun _ _ _ _ O φ => exists_ratFunc_place_extension O φ

end UniformPoints2.DiscreteValuationDerivation.C
