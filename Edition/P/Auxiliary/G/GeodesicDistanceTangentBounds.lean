/- Reading edition
Uses convexity of corrected squared distance along geodesics to derive endpoint
inequalities involving the normalized distance derivative.
-/

module

public import P.Auxiliary.G.GeodesicValuationDistanceConvexity

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.planeCurveHeightBound

theorem convex_tangent_le_endpoints {g : ℝ → ℝ} {m r : ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hm : HasDerivAt g m r) : g r - r * m ≤ g 0 ∧ g r + (1 - r) * m ≤ g 1 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hg.slope_le_of_hasDerivAt (Set.left_mem_Icc.2 zero_le_one) hr' hr.1 hm
  have h1 := hg.le_slope_of_hasDerivAt hr' (Set.right_mem_Icc.2 zero_le_one) hr.2 hm
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hr.1)] at h0
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hr.2)] at h1
  constructor <;> linarith

variable {P : Type} (G : GeodesicValuation P)

theorem d_geodesic_zero_left (a b q : P) : G.d q (G.interp a b 0) = G.d q a := by
  have h := (G.interp_distances a b 0 (Set.left_mem_Icc.2 zero_le_one)).1
  have h1 := G.d_triangle q a (G.interp a b 0)
  have h2 := G.d_triangle q (G.interp a b 0) a
  rw [G.d_comm (G.interp a b 0)] at h2
  linarith

theorem d_geodesic_one_right (a b q : P) : G.d q (G.interp a b 1) = G.d q b := by
  have h := (G.interp_distances a b 1 (Set.right_mem_Icc.2 zero_le_one)).2
  have h1 := G.d_triangle q b (G.interp a b 1)
  have h2 := G.d_triangle q (G.interp a b 1) b
  rw [G.d_comm b] at h1
  linarith

private theorem geodesic_dist_sq_convex_bound (a b q : P) {x y t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.interp a b ((1 - t) * x + t * y)) ^ 2 ≤ (1 - t) * G.d q (G.interp a b x) ^ 2 +
      t * G.d q (G.interp a b y) ^ 2 - t * (1 - t) * ((x - y) * G.d a b) ^ 2 := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hs : (1 - t) * x + t * y ∈ Set.Icc (0 : ℝ) 1 :=
    convex_Icc (𝕜 := ℝ) (0 : ℝ) 1 hx hy ht' ht.1 (by ring)
  have h := G.dist_sq_le_of_segment (x := G.interp a b x) (v := G.interp a b y) (c := G.interp a b ((1 - t) * x + t * y)) ht ?_ ?_ q
  · rw [G.d_geodesic_geodesic a b hx hy, mul_pow, sq_abs, ← mul_pow] at h
    simpa only [G.d_comm q] using h
  · rw [G.d_geodesic_geodesic a b hx hs, G.d_geodesic_geodesic a b hx hy, show x - ((1 - t) * x + t * y) = t * (x - y) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [G.d_geodesic_geodesic a b hs hy, G.d_geodesic_geodesic a b hx hy, show (1 - t) * x + t * y - y = (1 - t) * (x - y) by ring,
      abs_mul, abs_of_nonneg ht', mul_assoc]

theorem convexOn_corrected_dist_sq (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.interp a b s) ^ 2 - (s * G.d a b) ^ 2 := by
  refine ⟨convex_Icc .., fun x hx y hy u t hu ht hut => ?_⟩
  obtain rfl : u = 1 - t := by linarith
  have := geodesic_dist_sq_convex_bound G a b q hx hy ⟨ht, sub_nonneg.1 hu⟩
  simp only [smul_eq_mul]
  linarith

theorem geodesic_deriv_endpoint_bounds (a b q : P) {r k : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-k * G.d a b) r) :
    G.d q (G.interp a b r) ^ 2 + (r * G.d a b) ^ 2 + 2 * (G.d q (G.interp a b r) * k) * (r * G.d a b) ≤ G.d q a ^ 2 ∧
    G.d q (G.interp a b r) ^ 2 + ((1 - r) * G.d a b) ^ 2 - 2 * (G.d q (G.interp a b r) * k) * ((1 - r) * G.d a b) ≤
      G.d q b ^ 2 := by
  have h := convex_tangent_le_endpoints (convexOn_corrected_dist_sq G a b q) hr
    ((hd.fun_pow 2).fun_sub (((hasDerivAt_id' r).mul_const (G.d a b)).fun_pow 2))
  simp only [d_geodesic_zero_left, d_geodesic_one_right] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem exists_has_deriv_at_neg_mul_dist {a b q : P} {r : ℝ} (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.interp a b s)) r) :
    ∃ k, HasDerivAt (fun s => G.d q (G.interp a b s)) (-k * G.d a b) r :=
  ⟨-(deriv (fun s => G.d q (G.interp a b s)) r / G.d a b), by
    rw [neg_neg, div_mul_cancel₀ _ hab.ne']; exact hd.hasDerivAt⟩

theorem exists_cos_eq_of_abs_lt_one {k : ℝ} (hk : |k| < 1) : ∃ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ = k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  refine ⟨Real.arccos k, ⟨Real.arccos_pos.2 h2, ?_⟩, Real.cos_arccos h1.le h2.le⟩
  exact (Real.arccos_le_pi k).lt_of_ne fun h => h1.not_ge (Real.arccos_eq_pi.1 h)

end AuxiliaryTheory.planeCurveHeightBound
