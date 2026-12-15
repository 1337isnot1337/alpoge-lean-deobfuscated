/- Reading edition
Derives a product bound for Gram determinants from the basic Gram determinant properties,
via a reduction through a product index equivalence.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.F.FrameDeterminantBounds

namespace ProjectiveVarieties2.OperatorModel
open SmoothHypersurfaces2.OperatorModel

theorem gram_det_bound_of_properties : GramDeterminantProperties → GramDeterminantProductBound := fun gp N n r x T A l S u s hT hs => by
  obtain ⟨w, μ, a, b, κ, c, d⟩ := FrameDeterminantBounds2.norm_det_block_eq gp finProdFinEquiv x T A l S hT
  have e := pow_le_pow_left₀ (norm_nonneg _) (hs w a) 2
  rw [norm_mul] at e
  rw [norm_mul, b, d]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul c e (sq_nonneg _) (by positivity)) (sq_nonneg μ))

end ProjectiveVarieties2.OperatorModel
