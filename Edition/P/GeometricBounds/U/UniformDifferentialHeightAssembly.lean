/- Reading edition
Derives the uniform differential height bound for genus g curves over fields of bounded
degree by applying the top-level smooth hypersurface ingredients to the imported diagonal
point height estimate.
-/

import P.GeometricBounds.S.SmoothHypersurfaceIngredientBundle
import P.GeometricBounds.T.TwoStepMordellConeBound

namespace ArithmeticCore.MilnorWood2

theorem reciprocalTaylorHeight (s g : ℕ) (pos : 0 < g) (le : g ≤ s) : UniformDifferentialHeightBound g s (1 / (s + 1)) (nestedBound2 22 s + 4 * s) :=
  Approximation3.point_height_transfer_steps.top Genus2.LaurentFiltrations.gradedFamily g s _ _ pos (importedPointHeightDiagonal.2 s g pos le)

end ArithmeticCore.MilnorWood2
