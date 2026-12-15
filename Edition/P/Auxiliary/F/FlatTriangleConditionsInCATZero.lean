/- Reading edition
Defines exact equality in the CAT(0) comparison inequality along a geodesic. Propagates
this flatness across parameters and vertices and derives a law-of-cosines formula for
distances between geodesic points.
-/

module

public import P.Auxiliary.G.GeodesicInterpolationProperties

@[expose] public section

open Filter Topology Set
namespace AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

def IsFlatAt (z x y : X) (t : ℝ) : Prop :=
  dist z (interp x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem IsFlatAt.symm {z x y : X} {t : ℝ} (h : IsFlatAt z x y t) (ht : t ∈ Icc (0:ℝ) 1) :
    IsFlatAt z y x (1 - t) := by
  unfold IsFlatAt at *
  rw [← interp_symm x y ht, h, dist_comm y x]
  ring

theorem IsFlatAt.of_le2 {z x y : X} {τ t : ℝ} (h : IsFlatAt z x y τ) (h0 : 0 < τ) (hle : τ ≤ t)
    (h1 : t ≤ 1) : IsFlatAt z x y t := by
  have htPos : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htPos.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 htPos, (div_le_one htPos).2 hle, (div_mul_cancel₀ τ htPos.ne').symm⟩
  have hg : interp x (interp x y t) u = interp x y (u * t) := by
    simpa [interp_zero] using interp_interp x y (r := 0) ⟨le_rfl, zero_le_one⟩ ht ⟨hu0.le, hu1⟩
  have h2 := dist_sq_interp_le x (interp x y t) z ⟨hu0.le, hu1⟩
  unfold IsFlatAt at *
  rw [hg, dist_left_geodesic x y ht, h] at h2
  exact le_antisymm (dist_sq_interp_le x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem IsFlatAt.all {z x y : X} {τ t : ℝ} (h : IsFlatAt z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : IsFlatAt z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.of_le2 hτ.1 hle ht.2
  · have hs := (h.symm (Ioo_subset_Icc_self hτ)).of_le2 (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using hs.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma le_of_forall_le_add_mul {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E := by
  refine ge_of_tendsto (?_ : Tendsto (fun t : ℝ => E + t * K) (𝓝[>] 0) (𝓝 E)) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => E + t * K).tendsto' 0 E (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using h t ht

theorem half_mem_Ioo : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem IsFlatAt.cycle_midpoint {z x y : X} (h : IsFlatAt z x y (1 / 2)) : IsFlatAt y z x (1 / 2) := by
  unfold IsFlatAt
  refine le_antisymm (dist_sq_interp_le z x y half_mem_Icc) ?_
  apply le_of_forall_le_add_mul (K := dist y (interp z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  obtain ⟨p, hp⟩ : ∃ p, p = interp x y t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = interp z p (1 / 2) := ⟨_, rfl⟩
  have hE : dist z p ^ 2
      = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
    hp ▸ h.all half_mem_Ioo ht'
  have hxp : dist x p = t * dist x y := hp ▸ dist_left_geodesic x y ht'
  have hX := dist_sq_interp_le z p x half_mem_Icc
  have hL := dist_sq_interp_le x y r ht'
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ dist_geodesic_right z p half_mem_Icc
  have hrn : dist r (interp z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ dist_interp_common_left_le z p x half_mem_Icc
  rw [← hp, hrp] at hL
  rw [← hr, hxp, dist_comm x z, dist_comm x r] at hX
  have hConvex : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
  have hDistLe : dist y r ≤ dist y (interp z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (interp z x (1 / 2)) r, dist_comm r (interp z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg hDistLe 2, hConvex, hE]

theorem IsFlatAt.cyclic_of_mem_Ioo {z x y : X} {τ t : ℝ} (h : IsFlatAt z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : IsFlatAt y z x t :=
  (h.all hτ half_mem_Icc).cycle_midpoint.all half_mem_Ioo ht

theorem dist_geodesic_sq_of_interior_eq {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : IsFlatAt z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (interp z x s) (interp z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have hHalfMem : s / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg : interp z (interp z x s) (1 / 2) = interp z x (s / 2) := by
    simpa [interp_zero, div_eq_inv_mul] using
      interp_interp z x (r := 0) ⟨le_rfl, zero_le_one⟩ hs half_mem_Icc
  have e2 : dist y (interp z x s) ^ 2 = _ := h.cyclic_of_mem_Ioo hτ hs
  have hA : IsFlatAt y z (interp z x s) (1 / 2) := by
    have e1 : dist y (interp z x (s / 2)) ^ 2 = _ := h.cyclic_of_mem_Ioo hτ hHalfMem
    unfold IsFlatAt
    rw [hg, e1, e2, dist_left_geodesic z x hs]
    ring
  have hR : dist (interp z x s) (interp y z (1 - t)) ^ 2 = _ :=
    hA.cyclic_of_mem_Ioo half_mem_Ioo ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [interp_symm z y ht, hR, dist_comm (interp z x s) y, e2, dist_comm (interp z x s) z,
    dist_left_geodesic z x hs, dist_comm y z, dist_comm y x]
  ring

end AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
