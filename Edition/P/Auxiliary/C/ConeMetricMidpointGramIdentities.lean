/- Reading edition
Establishes Gram pairing identities for midpoints in a cone metric space, including the
squared norm of a midpoint and translation invariance of distance under additive Gram
pairing.
-/

module

public import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics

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

theorem norm_mid_sq (x y : X) :
    norm2 (mid x y) ^ 2 = (norm2 x ^ 2 + norm2 y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [mid_eq_half_smul_box, normOf_smul, mul_pow, normOf_box_sq, dist_sq_eq_norm_sq_sub_inner]; push_cast; ring

theorem dist_add_add_of_gram_additive {z x y : X} (e : pairing2 z (x ⊞₂ y) = pairing2 z x + pairing2 z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have hMidpointDistSq : dist z (interp x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 := gram_mid_eq_half z x y
    rw [e] at h1
    have h2 := norm_mid_sq x y
    simp only [pairing2] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := dist_geodesic_sq_of_interior_eq (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ hMidpointDistSq
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (interp z x (1 / 2)) (interp z y (1 / 2)) ^ 2 = _
    rw [hf]; ring
  have hm' := (sq_eq_sq₀ dist_nonneg (by positivity)).1 hm
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [MetricCone.dist_smul_smul, mid_comm x z, mid_comm y z, hm']; push_cast; ring

end MetricCone

end AuxiliaryTheory
