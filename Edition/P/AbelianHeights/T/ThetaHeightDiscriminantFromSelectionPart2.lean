/- Reading edition
Derives the theta height discriminant bound from a uniform prime selection hypothesis by
feeding frame bounds into the general bounding lemma.
-/

import P.AbelianHeights.L.LatticeThetaConeFinalAssemblyPart2
import P.AbelianHeights.E.EventualFrameHeightUpperAssembly
import P.AbelianHeights.D.DiagonalThetaConstantFactorization

namespace ArithmeticCore.AbelianHeights2

theorem theta_height_discr_bound_of_selection (hC : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound) : thetaHeightDiscriminantBound :=
  theta_height_bound_of_frame_bounds eventual_frame_height_lower eventual_level_structure
    (eventual_frame_height_upper hC exists_lattice_theta_cone2) diagonal_theta_factorization

end ArithmeticCore.AbelianHeights2
