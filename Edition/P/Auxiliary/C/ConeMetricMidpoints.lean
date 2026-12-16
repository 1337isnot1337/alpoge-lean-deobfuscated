/- Reading edition
In a complete CAT(0) MetricCone, gives midpoint pairing2 and norm2^2, and shows dist
(x ⊞₂ z) (y ⊞₂ z) = dist x y if pairing2 z (x ⊞₂ y) = pairing2 z x + pairing2 z y.
-/

module

public import P.Auxiliary.O.OppositePairsAndCompatibleTranslations

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

namespace MetricCone
variable {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
open CompleteCATZeroSpace

theorem gram_mid_eq_half (z x y : X) : pairing2 z (mid x y) = pairing2 z (x ⊞₂ y) / 2 := by
  rw [mid_eq_half_smul_box, inner_smul_right2]; push_cast; ring

theorem norm_mid_sq (x y : X) : norm2 (mid x y) ^ 2 = (norm2 x ^ 2 + norm2 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [mid_eq_half_smul_box, normOf_smul, mul_pow, normOf_box_sq, dist_sq_eq_norm_sq_sub_inner]; push_cast; ring

theorem dist_add_add_of_gram_additive {z x y : X} (e : pairing2 z (x ⊞₂ y) = pairing2 z x + pairing2 z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (interp x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, dist_sq_eq_norm_sq_sub_inner z, gram_mid_eq_half, norm_mid_sq, e, dist_sq_eq_norm_sq_sub_inner z x, dist_sq_eq_norm_sq_sub_inner z y]; ring
  have flat := dist_geodesic_sq_of_interior_eq (by norm_num) cn hHalfMem hHalfMem
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [box_comm x, box_comm y, box, box, dist_smul_smul, mul_pow, mid, mid, flat]
  push_cast; ring

end MetricCone

end AuxiliaryTheory
