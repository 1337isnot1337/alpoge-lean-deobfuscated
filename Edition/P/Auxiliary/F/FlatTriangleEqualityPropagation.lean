/- Reading edition
Shows that equality in the CAT(0) inequality at one interior parameter propagates across
the triangle and yields Euclidean distances between points on its sides.
-/

module

public import P.Auxiliary.C.CATZeroGeodesicInterpolation

@[expose] public section

open Filter Topology Set
namespace AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

def IsFlatAt (z x y : X) (t : ℝ) : Prop :=
  dist z (interp x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem IsFlatAt.symm {z x y : X} {t : ℝ} (h : IsFlatAt z x y t) (ht : t ∈ Icc (0:ℝ) 1) : IsFlatAt z y x (1 - t) := by
  rw [IsFlatAt, ← interp_symm x y ht, h, dist_comm y x]
  ring

theorem IsFlatAt.of_le2 {z x y : X} {τ t : ℝ} (h : IsFlatAt z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    IsFlatAt z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := interp_interp x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [interp_zero, mul_zero, zero_add] at e
  have hInterpRelation := dist_sq_interp_le x (interp x y t) z hr
  rw [e, h, dist_left_geodesic x y ht] at hInterpRelation
  exact le_antisymm (dist_sq_interp_le x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem IsFlatAt.all {z x y : X} {τ t : ℝ} (h : IsFlatAt z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    IsFlatAt z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.of_le2 hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).of_le2 (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem IsFlatAt.cycle_midpoint {z x y : X} (h : IsFlatAt z x y (1 / 2)) : IsFlatAt y z x (1 / 2) := by
  have hThirdMem : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (dist_sq_interp_le z x y half_mem_Icc) ?_
  rw [IsFlatAt] at h
  have hzu := dist_left_geodesic z x half_mem_Icc
  have hxu := dist_geodesic_right z x half_mem_Icc
  generalize interp z x (1 / 2) = u at hzu hxu ⊢
  have hz := dist_sq_interp_le u y z hThirdMem
  have hx := dist_sq_interp_le u y x hThirdMem
  have hy := dist_geodesic_right u y hThirdMem
  generalize interp u y (1 / 3) = q at hz hx hy
  have hq := dist_sq_interp_le x y q half_mem_Icc
  have hTriangle := dist_triangle z q (interp x y (1 / 2))
  have hP : 0 ≤ dist z (interp x y (1 / 2)) := dist_nonneg
  generalize interp x y (1 / 2) = p at h hq hTriangle hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP hTriangle 2
  have hDistSubZero : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem half_mem_Ioo : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem IsFlatAt.cyclic_of_mem_Ioo {z x y : X} {τ t : ℝ} (h : IsFlatAt z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    IsFlatAt y z x t := (h.all hτ half_mem_Icc).cycle_midpoint.all half_mem_Ioo ht

theorem dist_geodesic_sq_of_interior_eq {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : IsFlatAt z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (interp z x s) (interp z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : IsFlatAt y z x s := h.cyclic_of_mem_Ioo hτ hs
  have h₂ : IsFlatAt y z x (1 / 2 * s) := h.cyclic_of_mem_Ioo hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := interp_interp z x (left_mem_Icc.2 zero_le_one) hs half_mem_Icc
  rw [interp_zero, mul_zero, zero_add] at e
  have h₃ : IsFlatAt y z (interp z x s) (1 / 2) := by
    rw [IsFlatAt, e, h₂, h₁, dist_left_geodesic z x hs]
    ring
  have h₄ := (h₃.cyclic_of_mem_Ioo half_mem_Ioo (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [IsFlatAt, ← interp_symm z y ht, dist_comm (interp z x s) y, h₁, dist_comm (interp z x s) z,
    dist_left_geodesic z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
