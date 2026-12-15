/- Reading edition
States the pointed differential height bound with explicit tolerance 1/(s+1) and an
explicit additive constant from iterated nested bounds plus a linear correction.
-/

import P.GeometricBounds.D.DifferentialHeightEstimatesAssembly
import P.GeometricBounds.T.ThreeStepMordellConeCorollaries

namespace ArithmeticCore.MilnorWood2

theorem pointed_differential_height_bound (s g n : ℕ) (pos : 0 < g) (le : g + n ≤ s) :
    PointedDifferentialHeightBound g n s (1 / (s + 1)) (nestedBound2 23 s + 4 * s) :=
  StepBounds.LocalGermData.grid_extension_and_elimination.1 g n s _ _ pos (importedPairHeightDiagonal.2 s g n pos le).1

end ArithmeticCore.MilnorWood2
