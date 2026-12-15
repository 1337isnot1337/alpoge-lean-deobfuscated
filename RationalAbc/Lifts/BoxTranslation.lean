import RationalAbc.Lifts.FlatTriangle
import RationalAbc.Lifts.ConeAlgebra

/-!
# Adding the same vector to two endpoints

A box sum in a metric cone can contract distances. When the pairing
with the added vector is additive across the two endpoints, the
CAT(0) inequality is sharp at their midpoint. Flat triangle rigidity
then makes the two new midpoints exactly half as far apart as the
endpoints. Doubling gives the claimed isometry for this pair.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Set
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Lifts.MetricCone

open HadamardSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M67763 · lines 16–17
theorem coneInner_mid (z x y : X) : coneInner z (mid x y) = coneInner z (x ⊞₂ y) / 2 := by
  rw [mid_eq_half_smul_box, coneInner_smul_right]
  push_cast
  ring

-- Project 11 · P.M67763 · lines 19–20
theorem coneNorm_mid_sq (x y : X) :
    coneNorm (mid x y) ^ 2 = (coneNorm x ^ 2 + coneNorm y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [mid_eq_half_smul_box, coneNorm_smul, mul_pow, coneNorm_box_sq, dist_sq_eq]
  push_cast
  ring

-- Project 11 · P.M67763 · lines 22–30
theorem dist_box_eq_of_additive {z x y : X}
    (e : coneInner z (x ⊞₂ y) = coneInner z x + coneInner z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have cn : CNEquality z x y (1 / 2) := by
    rw [CNEquality, ← mid, dist_sq_eq z, coneInner_mid, coneNorm_mid_sq, e, dist_sq_eq z x, dist_sq_eq z y]
    ring
  have flat := CNEquality.dist_sq CNEquality.half_interior cn half half
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [box_comm x, box_comm y, box, box, dist_smul, mul_pow, mid, mid, flat]
  push_cast
  ring

end RationalAbcReading.Lifts.MetricCone
